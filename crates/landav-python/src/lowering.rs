//! Translating typed Python into the language-neutral numeric fragment.
//!
//! # This is the only file that knows both languages
//!
//! Non-negotiable 4 says no Python assumption may live outside this crate, and
//! the crate graph enforces the direction: `landav-python` depends on
//! `landav-its`, never the reverse. Everything Python-specific about the
//! lowering therefore lives here — that `range` is a builtin with one, two or
//! three arguments; that a bare integer in a condition means `!= 0`; that
//! `x += 1` means `x = x + 1`; that a string constant at the top of a body is
//! a docstring and not a value. [`landav_its`] knows none of it, and receives
//! a [`landav_its::SourceProgram`] built out of integers, arithmetic and three control
//! constructs.
//!
//! # "Typed" means proved, not annotated
//!
//! The story is *typed* Python, and the fragment's contract is that every
//! variable denotes a mathematical integer. Python will not tell us that, so
//! `integer_names` below works it out: parameters annotated `int` are the seed, and
//! a local joins them only if **every** assignment to it has an integer
//! right-hand side. That is a least-fixed-point computation, started
//! optimistically and refined until it stops shrinking.
//!
//! A name that does not survive is not guessed at — every read of it **that
//! needs the value** becomes [`Construct::NonIntegerValue`], naming the
//! variable. Guessing here is the shortest path to an unsound bound: a `float`
//! treated as an integer makes every guard mentioning it mean something else.
//!
//! A read nothing consumes is a different matter (`LAN-117`). `return x` and
//! `y = x` cost one step whatever `x` holds, and the hole that stood there
//! never bounded a *cost*: it stood for an unknown *value*, which the engine
//! already tracks per name and which refuses, as above, at the guard or the
//! `range` that finally reads it. So a bare name or a non-integer constant at
//! the root of a discarded value is one step, and a binding to a name this
//! fragment cannot hold is a declared statement that costs the value plus one
//! step and forgets that name. On the standard library that is a third of
//! every hole, and most of them were on `return self.x` and `name = value`.
//!
//! # Refusal is the default, not the exception
//!
//! Every `match` over a Python node ends in an arm that produces an
//! `Unsupported` node. That inversion is the whole of `LAN-67` criterion 4: in
//! a translator whose fallback skips what it does not recognise, silence is
//! free and a diagnostic must be remembered; here, *not thinking about a
//! construct* produces a loud refusal rather than a quiet unsound bound. There
//! is no arm anywhere below that drops a node on the floor.
//!
//! # Traversal
//!
//! Expressions and conditions are translated through an explicit worklist,
//! because their depth is bounded only by `MAX_EXPRESSION_DEPTH` (10 000) and a
//! recursive translation of a chain that long risks the stack — an abort, not
//! an error. Statement bodies are translated recursively, which is safe because
//! the byte-level guard in this crate's `syntax` module rejects block nesting past
//! `MAX_NESTING_DEPTH` (120) before the parser ever runs.

use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    path::Path,
    sync::OnceLock,
};

use landav_bound::{Origin, Symbol};
use landav_fdk::{Signature, SignaturePack};
use landav_its::{
    ArithOp, CompareOp, Composed, CondId, Construct, DeclaredEffect, ExprId, Extent, InheritedHole,
    Locals, RangeSpec, SourceProgramBuilder, StmtId, VarName, Writes,
};
use ruff_python_ast::{self as ast, Expr, Stmt};
use ruff_text_size::{Ranged, TextRange};

use crate::{
    analysis::parse_guarded, location::Location, lowered_function::LoweredFunction,
    python_error::PythonError, syntax::LineIndex,
};

/// The largest exponent a `**` may carry and stay in the fragment.
///
/// Matches [`landav_its::MAX_DEGREE`]: beyond it the lowering would refuse
/// anyway, and refusing here names the construct rather than the polynomial.
const MAX_EXPONENT: u32 = landav_its::MAX_DEGREE;

/// Translates every top-level function in `source` into the numeric fragment.
///
/// `path` is not read; it is the label stamped into every position, exactly as
/// in [`crate::analyze_module`].
///
/// A function is returned for **every** top-level `def`, whether or not it is
/// inside the fragment. Deciding that is [`landav_its::lower`]'s job, and it
/// answers with a named refusal per construct; returning only the functions
/// that happen to lower would throw that answer away and make coverage
/// unmeasurable, which is precisely what `LAN-68` needs.
///
/// # Errors
///
/// [`PythonError::Parse`] if `source` is not valid Python 3, or is nested more
/// deeply than the frontend will parse. Nothing else: a construct outside the
/// fragment is not an error here, it is an `Unsupported` node in the program.
pub fn lower_module(path: &Path, source: &str) -> Result<Vec<LoweredFunction>, PythonError> {
    lower_module_with(path, source, AnnotationTrust::default(), None, None)
}

/// The sibling methods a call may be resolved against, keyed by qualified
/// name (`Class.method`). `LAN-113`.
///
/// # What this is, and is not
///
/// `self.m()` inside `class C` where `def m` is in the same class body is a
/// call to a *known function* - the one the frontend lowered under `C.m` - and
/// the engine has already derived its bound. This table carries the bounds
/// that came back **constant**: a sibling that costs `k` steps and nothing in
/// the caller's variables can be declared at the call site exactly as a
/// signature row is, with `steps = k`. That is the narrow, intra-class,
/// constant-only first form of path-level composition (F-037), reusing the
/// existing [`DeclaredEffect`] mechanism and no new node.
///
/// It is **not** a signature pack. A row is a claim somebody wrote down; an
/// entry here is a bound the engine derived in this very module, keyed by
/// definition site. A method the class merely *inherits* has no definition in
/// this body, so it is never here and the call stays a hole; an *override* in a
/// subclass cannot be seen from here at all, which is why a bound resting on
/// an entry publishes a `same-class-method` premise - the late-binding
/// assumption is real and is said, not hidden.
///
/// # Why it is a fixed point and not a dependency graph
///
/// The driver lowers a module, derives every bound, enters each constant one
/// here, and lowers again - until a round adds nothing. A method in a call
/// cycle (`a` calls `self.b()`, `b` calls `self.a()`) has an unresolved hole in
/// every round, so its bound is never constant and it never enters the table:
/// recursion excludes itself, and a chain `a -> b -> c` resolves one link per
/// round. No cycle detection, because there is nothing to detect.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Siblings {
    costs: BTreeMap<String, SiblingCost>,
}

/// What a sibling method costs, as far as its caller can use it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SiblingCost {
    /// A constant: declared at the call site as that many steps (`LAN-113`).
    Constant(DeclaredEffect),
    /// An exact, non-constant bound over the sibling's own parameters
    /// (`LAN-116`). `params` are the sibling's parameters as written,
    /// receiver excluded, so a call's positional arguments can be mapped onto
    /// the bound's variables by position.
    Exact {
        /// The sibling's derived bound, in its own variables.
        bound: landav_bound::Bound,
        /// The sibling's parameters, receiver excluded, in order.
        params: Vec<String>,
    },
    /// A partial bound: exact apart from named regions the sibling could not
    /// derive, none of which is a call (`LAN-126`). The regions come to the
    /// caller as inherited holes; the bound mentions their variables beside
    /// the sibling's parameters.
    Partial {
        /// The sibling's derived bound, in its own variables and hole
        /// variables.
        bound: landav_bound::Bound,
        /// The sibling's parameters, receiver excluded, in order.
        params: Vec<String>,
        /// The sibling's undischarged regions.
        holes: Vec<InheritedHole>,
    },
}

impl Siblings {
    /// Records that the method `qualified` (`Class.method`) costs `effect`.
    pub fn insert(&mut self, qualified: impl Into<String>, effect: DeclaredEffect) {
        self.costs
            .insert(qualified.into(), SiblingCost::Constant(effect));
    }

    /// Records that the method `qualified` has the exact bound `bound` over
    /// `params`. `LAN-116`.
    pub fn insert_bound(
        &mut self,
        qualified: impl Into<String>,
        bound: landav_bound::Bound,
        params: Vec<String>,
    ) {
        self.costs
            .insert(qualified.into(), SiblingCost::Exact { bound, params });
    }

    /// Records that the method `qualified` has the partial bound `bound` over
    /// `params`, apart from `holes`. `LAN-126`.
    pub fn insert_partial(
        &mut self,
        qualified: impl Into<String>,
        bound: landav_bound::Bound,
        params: Vec<String>,
        holes: Vec<InheritedHole>,
    ) {
        self.costs.insert(
            qualified.into(),
            SiblingCost::Partial {
                bound,
                params,
                holes,
            },
        );
    }

    /// What `qualified` costs, if it is a composable sibling.
    #[must_use]
    pub fn cost_of(&self, qualified: &str) -> Option<&SiblingCost> {
        self.costs.get(qualified)
    }

    /// Whether any sibling is recorded.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.costs.is_empty()
    }

    /// How many siblings are recorded.
    #[must_use]
    pub fn len(&self) -> usize {
        self.costs.len()
    }
}

/// Every `Class.method` that some other class in `statements` subclasses and
/// redefines. `LAN-116`.
///
/// The override decision: a method a subclass in this module replaces is never
/// composed at a call site, because `self.m()` may reach the override and a
/// composed bound would then be a confidently wrong *shape*, not merely a
/// wrong constant. Only direct bases spelled as a bare name are seen; an
/// override in another module cannot be, and the `same-class-method` premise
/// is what still says so for those.
fn overridden_in_module<'a>(statements: impl IntoIterator<Item = &'a Stmt>) -> BTreeSet<String> {
    let mut overridden = BTreeSet::new();
    for statement in statements {
        let Stmt::ClassDef(class) = statement else {
            continue;
        };
        let bases: Vec<&str> = class
            .bases()
            .iter()
            .filter_map(|base| match base {
                Expr::Name(name) => Some(name.id.as_str()),
                _ => None,
            })
            .collect();
        if bases.is_empty() {
            continue;
        }
        for member in &class.body {
            let method = match member {
                Stmt::FunctionDef(def) => def.name.as_str(),
                _ => continue,
            };
            for base in &bases {
                overridden.insert(format!("{base}.{method}"));
            }
        }
    }
    overridden
}

/// [`lower_module`], choosing which annotations a collection's length may be
/// read from.
///
/// # Why this is a run-level choice
///
/// `LAN-106` admits `Sequence` and the other abstract sized types, whose length
/// is a user `__len__` trusted to equal the number of iterations. That is a
/// weaker premise than a concrete builtin carries, and every bound resting on
/// it says so - see [`landav_its::SourceProgram::rests_on_a_protocol`].
///
/// Saying so is not the same as being able to *act* on it. This makes the
/// premise a switch: run once with [`AnnotationTrust::Protocols`] and once with
/// [`AnnotationTrust::ConcreteOnly`], and the results that differ are exactly
/// the ones the weaker trust bought. A reader who cannot accept it does not
/// have to take the tool's word for which numbers it touched.
///
/// # Errors
///
/// What a module says about a store on `self` in each of its classes.
/// `LAN-120`.
///
/// `self.attr = v` is `object.__setattr__` - a dictionary write, or a slot
/// write, one step either way - unless the receiver's type intercepts it: a
/// `__setattr__` of its own, a data descriptor for `attr` (a `property`, a
/// custom descriptor; both are bound at class level), or a metaclass or class
/// decorator that may install any of those. The receiver's exact type is unknown, but it is
/// *some* instance of the enclosing class, so the classes that matter are the
/// enclosing class, every same-module subclass of it (the instance may be one),
/// and every same-module base of those (the method resolution order runs
/// through them). That is the **chain**, and these are its facts.
///
/// What the chain cannot see - a base imported from elsewhere, a subclass in
/// another module - is the `plain-attribute-store` premise the bound is
/// published with, exactly as `same-class-method` says for a sibling call.
/// Which builtin collection a class only ever stores into one of its fields.
/// `LAN-127`.
///
/// The *kind* rather than merely "a collection", because a row keyed by method
/// name needs it: `pop` means an amortised slot read on a list and a user-code
/// hash on a dict. No row discriminates on it today, and recording it is what
/// makes one possible without re-deriving this.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum FieldKind {
    List,
    Dict,
    Set,
}

/// The kind a stored value is, when it is plainly a builtin collection.
///
/// A *display* says what it is with no help: `[]` is a list whatever the module
/// has done to the name `list`. A constructor call does not, so `list()` counts
/// only when the module has not rebound `list`, and a module whose bindings
/// could not be enumerated gets nothing - the same fail-closed rule the
/// signature pack uses for a bare callee name.
///
/// A comprehension is deliberately absent. `self.rows = [r for r in src]` is a
/// list, and admitting it would be sound; it is left out because `LAN-127` was
/// measured over displays and constructors, and widening the input to a
/// measurement after taking it is how a number stops meaning anything.
fn stored_field_kind(value: &Expr, module_bound: Option<&BTreeSet<String>>) -> Option<FieldKind> {
    match value {
        Expr::List(_) => Some(FieldKind::List),
        Expr::Dict(_) => Some(FieldKind::Dict),
        Expr::Set(_) => Some(FieldKind::Set),
        Expr::Call(call) => {
            let Expr::Name(name) = call.func.as_ref() else {
                return None;
            };
            if module_bound?.contains(name.id.as_str()) {
                return None;
            }
            match name.id.as_str() {
                "list" => Some(FieldKind::List),
                "dict" => Some(FieldKind::Dict),
                "set" => Some(FieldKind::Set),
                _ => None,
            }
        }
        _ => None,
    }
}

#[derive(Debug, Default)]
struct StoreFacts {
    /// Classes whose chain intercepts every store.
    intercepted: BTreeSet<String>,
    /// Per class, every name bound at class level anywhere in its chain.
    class_level: BTreeMap<String, BTreeSet<String>>,
    /// Per class, per field, every kind the chain stores into it. `LAN-127`.
    ///
    /// `None` in the set stands for a store this pass cannot classify - an
    /// augmented store, a loop target, a value that is not a display or a
    /// builtin constructor - and its presence disqualifies the field however
    /// many classifiable stores sit beside it. A field is a collection
    /// receiver only when this set is exactly one `Some`.
    field_kinds: BTreeMap<String, BTreeMap<String, BTreeSet<Option<FieldKind>>>>,
}

impl StoreFacts {
    /// Whether `self.attr = v` in a method of `class` is a plain store, as
    /// far as this module can say. A class the module does not define answers
    /// `false`: there is no chain to read.
    fn plain(&self, class: &str, attr: &str) -> bool {
        !self.intercepted.contains(class)
            && self
                .class_level
                .get(class)
                .is_some_and(|names| !names.contains(attr))
    }

    /// The one builtin collection kind `class`'s chain stores into `attr`, or
    /// `None` when the chain stores more than one, stores something this pass
    /// cannot classify, stores nothing at all, or is a chain whose stores do
    /// not mean what they say. `LAN-127`.
    ///
    /// # Why this is [`Self::plain`] plus a kind
    ///
    /// Every reason a `self.attr = v` is not a plain store is a reason the
    /// *kind* of what is stored cannot be trusted either. A `__setattr__` in
    /// the chain may store something else entirely; a class-level binding of
    /// `attr` may be a `property` whose getter returns anything. So this
    /// answers `None` wherever `plain` answers `false`, rather than restating
    /// the conditions.
    fn field_kind(&self, class: &str, attr: &str) -> Option<FieldKind> {
        if !self.plain(class, attr) {
            return None;
        }
        let kinds = self.field_kinds.get(class)?.get(attr)?;
        let [Some(kind)] = kinds.iter().copied().collect::<Vec<_>>()[..] else {
            return None;
        };
        Some(kind)
    }
}

/// Record every store `body` makes to `receiver.attr`, by kind. `LAN-127`.
///
/// Anything that binds `receiver.attr` and is not a plain assignment of a
/// classifiable value records `None`, which disqualifies the field. That is
/// the whole design: this pass does not need to understand a loop target or an
/// augmented store, it needs to **notice** one.
///
/// What it cannot notice is a store made some other way - `setattr(self, name,
/// {})`, a `__dict__` update, a store from outside the class entirely. Those
/// are not holes in the scan but the content of the premise this buys, which
/// says in as many words that nothing outside the class stores anything else.
fn collect_field_stores(
    body: &[Stmt],
    receiver: &str,
    module_bound: Option<&BTreeSet<String>>,
    into: &mut BTreeMap<String, BTreeSet<Option<FieldKind>>>,
) {
    let on_receiver = |target: &Expr| -> Option<String> {
        let Expr::Attribute(attribute) = target else {
            return None;
        };
        let Expr::Name(name) = attribute.value.as_ref() else {
            return None;
        };
        (name.id.as_str() == receiver).then(|| attribute.attr.to_string())
    };
    for statement in crate::syntax::stmt_tree(body) {
        match statement {
            Stmt::Assign(assign) => {
                for target in &assign.targets {
                    if let Some(attr) = on_receiver(target) {
                        let kind = stored_field_kind(&assign.value, module_bound);
                        into.entry(attr).or_default().insert(kind);
                    }
                }
            }
            Stmt::AnnAssign(assign) => {
                if let Some(attr) = on_receiver(&assign.target) {
                    let kind = assign
                        .value
                        .as_deref()
                        .and_then(|value| stored_field_kind(value, module_bound));
                    into.entry(attr).or_default().insert(kind);
                }
            }
            // Reads the field before it writes it, and the operator is
            // whatever is stored - so even though `self.rows += [x]` leaves a
            // list, it is not this pass's business to say so.
            Stmt::AugAssign(assign) => {
                if let Some(attr) = on_receiver(&assign.target) {
                    into.entry(attr).or_default().insert(None);
                }
            }
            Stmt::For(loop_stmt) => {
                if let Some(attr) = on_receiver(&loop_stmt.target) {
                    into.entry(attr).or_default().insert(None);
                }
            }
            Stmt::With(with) => {
                for item in &with.items {
                    if let Some(vars) = item.optional_vars.as_deref()
                        && let Some(attr) = on_receiver(vars)
                    {
                        into.entry(attr).or_default().insert(None);
                    }
                }
            }
            _ => {}
        }
    }
}

/// Whether `decorators` make this a method with no instance receiver.
///
/// A `@staticmethod`'s first parameter is an ordinary argument, and a
/// `@classmethod`'s is the class - so `first.attr = []` in either is not this
/// class's instance field, and reading it as one would attribute a kind to a
/// field the class never stores. Both are skipped; over-refusing a field costs
/// coverage and never soundness.
fn has_no_instance_receiver(decorators: &[ast::Decorator]) -> bool {
    crate::syntax::decorator_expressions(decorators).any(|decorator| {
        let named = match decorator {
            Expr::Name(name) => name.id.as_str(),
            Expr::Attribute(attribute) => attribute.attr.as_str(),
            _ => return false,
        };
        matches!(named, "staticmethod" | "classmethod")
    })
}

/// The [`StoreFacts`] of a module. `LAN-120`.
///
/// Conservative in every direction a static reading can be: a class decorator
/// of any kind intercepts (`@dataclass(frozen=True)` installs a `__setattr__`),
/// a metaclass intercepts, and any class-level binding of `attr` - a method, a
/// nested class, a plain class attribute, a `property` - refuses the store of
/// `attr`. `__slots__` does not intercept; see the note in the scan.
fn store_facts<'a>(
    statements: impl IntoIterator<Item = &'a Stmt>,
    module_bound: Option<&BTreeSet<String>>,
) -> StoreFacts {
    struct Own<'a> {
        bases: Vec<&'a str>,
        intercepts: bool,
        names: BTreeSet<String>,
        /// `LAN-127`: the kinds this class's own methods store per field.
        stores: BTreeMap<String, BTreeSet<Option<FieldKind>>>,
    }
    let mut own: BTreeMap<&str, Own<'_>> = BTreeMap::new();
    for statement in statements {
        let Stmt::ClassDef(class) = statement else {
            continue;
        };
        let bases = class
            .bases()
            .iter()
            .filter_map(|base| match base {
                Expr::Name(name) => Some(name.id.as_str()),
                _ => None,
            })
            .collect();
        let mut intercepts = !class.keywords().is_empty() || !class.decorator_list.is_empty();
        let mut names = BTreeSet::new();
        let mut stores: BTreeMap<String, BTreeSet<Option<FieldKind>>> = BTreeMap::new();
        for member in &class.body {
            match member {
                Stmt::FunctionDef(def) => {
                    intercepts |= def.name.as_str() == "__setattr__";
                    names.insert(def.name.to_string());
                    // `LAN-127`: what this method stores into `self.<field>`.
                    if !has_no_instance_receiver(&def.decorator_list)
                        && let Some(receiver) = def
                            .parameters
                            .posonlyargs
                            .first()
                            .or_else(|| def.parameters.args.first())
                    {
                        collect_field_stores(
                            &def.body,
                            receiver.parameter.name.as_str(),
                            module_bound,
                            &mut stores,
                        );
                    }
                }
                Stmt::ClassDef(def) => {
                    names.insert(def.name.to_string());
                }
                Stmt::Assign(assign) => {
                    for target in &assign.targets {
                        collect_target_names(target, &mut names);
                    }
                }
                Stmt::AnnAssign(assign) => collect_target_names(&assign.target, &mut names),
                Stmt::AugAssign(assign) => collect_target_names(&assign.target, &mut names),
                _ => {}
            }
        }
        // `__slots__` is deliberately *not* an interception (`LAN-121`): a slot
        // is a member descriptor whose `__set__` writes a fixed offset, the
        // same one step as a dictionary write, and a store to a name that is
        // not a slot raises in one step too. What a slotted chain may carry
        // besides - a `property`, a descriptor, a `__setattr__` - is checked
        // on its own above and below, per name and per chain.
        own.insert(
            class.name.as_str(),
            Own {
                bases,
                intercepts,
                names,
                stores,
            },
        );
    }
    let mut facts = StoreFacts::default();
    for class in own.keys() {
        // The class and its same-module subclasses, transitively ...
        let mut chain: BTreeSet<&str> = BTreeSet::new();
        let mut frontier = vec![*class];
        while let Some(current) = frontier.pop() {
            if !chain.insert(current) {
                continue;
            }
            frontier.extend(
                own.iter()
                    .filter(|(_, facts)| facts.bases.contains(&current))
                    .map(|(name, _)| *name),
            );
        }
        // ... and every same-module base of those, transitively.
        let mut frontier: Vec<&str> = chain.iter().copied().collect();
        while let Some(current) = frontier.pop() {
            let Some(facts) = own.get(current) else {
                continue;
            };
            for base in &facts.bases {
                if chain.insert(base) {
                    frontier.push(base);
                }
            }
        }
        let mut names = BTreeSet::new();
        let mut intercepted = false;
        // `LAN-127`: the kinds are unioned over the same chain, so a subclass
        // storing `{}` where the base stores `[]` leaves the field with two
        // kinds and no receiver. A chain is the right scope for exactly the
        // reason it is for `class_level`: the method being lowered may be
        // reached on any member of it.
        let mut kinds: BTreeMap<String, BTreeSet<Option<FieldKind>>> = BTreeMap::new();
        for member in &chain {
            if let Some(facts) = own.get(member) {
                intercepted |= facts.intercepts;
                names.extend(facts.names.iter().cloned());
                for (field, stored) in &facts.stores {
                    kinds.entry(field.clone()).or_default().extend(stored);
                }
            }
        }
        if intercepted {
            facts.intercepted.insert((*class).to_owned());
        }
        facts.class_level.insert((*class).to_owned(), names);
        facts.field_kinds.insert((*class).to_owned(), kinds);
    }
    facts
}

/// What one pass over a module tells every function in it. `LAN-116`,
/// `LAN-120`.
struct ModuleFacts {
    /// Every `Class.method` a subclass in the module redefines.
    overridden: BTreeSet<String>,
    /// What each class's chain says about a store on `self`.
    stores: StoreFacts,
    /// Names this module binds **once**, by an absolute import, to the module
    /// or attribute they stand for. `LAN-128`.
    imports: BTreeMap<String, String>,
    /// Names this module binds **once**, by a module-level `def`. `LAN-129`:
    /// a call to one of these resolves to that definition and nothing else
    /// the module says, so its derived bound may compose at the call site.
    functions: BTreeSet<String>,
}

/// The names a module binds exactly once, by a `def` or `async def` at module
/// level. `LAN-129`.
fn module_functions_of(statements: &[Stmt]) -> BTreeSet<String> {
    let mut bound_times: BTreeMap<String, usize> = BTreeMap::new();
    if !binding_sites(statements, &mut |name, _| {
        *bound_times.entry(name).or_default() += 1;
    }) {
        return BTreeSet::new();
    }
    statements
        .iter()
        .filter_map(|statement| match statement {
            Stmt::FunctionDef(def) => Some(def.name.to_string()),
            _ => None,
        })
        .filter(|name| bound_times.get(name).copied() == Some(1))
        .collect()
}

/// The names a module binds exactly once, by an absolute import, mapped to
/// what they import. `LAN-128`.
///
/// `import os` binds `os` to `os`; `import os.path as osp` binds `osp` to
/// `os.path`; `from threading import Lock as L` binds `L` to
/// `threading.Lock`. A name the module binds a second time any other way -
/// `os = fake()` further down, a `def os` - is not here at all: the pack is
/// keyed by what the name *means*, and a name with two meanings has none this
/// can use. A relative import names a module of this package and is skipped
/// for the same reason `binding_sites` skips it for `typing`.
///
/// # A lazy import binds nothing this can use
///
/// `lazy import os` (PEP 810, Python 3.15) does not import `os`. It binds
/// `os` to a promise, and the **first read of the name** runs the whole
/// module import. So `os.getcwd()` under a lazy import is not the one step
/// `LAN-128`'s row claims; it is one step plus however long importing `os`
/// takes, which is unbounded and is exactly the cost a row must not hide. A
/// lazily bound name is therefore absent from this map, and a call through it
/// keeps its `call` hole.
///
/// [`binding_sites`] does the opposite and still counts it, which is not an
/// inconsistency: a lazy import does bind the name, so it must still
/// disqualify a pack row keyed by that name. What changes under `lazy` is the
/// *cost* of reading it, not the *meaning*.
fn imports_of(statements: &[Stmt]) -> BTreeMap<String, String> {
    let mut bound_times: BTreeMap<String, usize> = BTreeMap::new();
    if !binding_sites(statements, &mut |name, _| {
        *bound_times.entry(name).or_default() += 1;
    }) {
        return BTreeMap::new();
    }
    let mut imports = BTreeMap::new();
    for statement in statements {
        match statement {
            Stmt::Import(node) => {
                if node.is_lazy {
                    continue;
                }
                for alias in &node.names {
                    let (bound, target) = match &alias.asname {
                        Some(name) => (name.to_string(), alias.name.to_string()),
                        None => {
                            let head = alias.name.split('.').next().unwrap_or(alias.name.as_str());
                            (head.to_owned(), head.to_owned())
                        }
                    };
                    imports.insert(bound, target);
                }
            }
            Stmt::ImportFrom(node) => {
                if node.is_lazy || node.level != 0 {
                    continue;
                }
                let Some(module) = node.module.as_ref() else {
                    continue;
                };
                for alias in &node.names {
                    if alias.name.as_str() == "*" {
                        continue;
                    }
                    let bound = alias
                        .asname
                        .as_ref()
                        .map_or_else(|| alias.name.to_string(), ToString::to_string);
                    imports.insert(bound, format!("{module}.{}", alias.name));
                }
            }
            _ => {}
        }
    }
    imports.retain(|name, _| bound_times.get(name).copied() == Some(1));
    imports
}

/// As [`lower_module`].
pub fn lower_module_with(
    path: &Path,
    source: &str,
    trust: AnnotationTrust,
    pack: Option<&SignaturePack>,
    siblings: Option<&Siblings>,
) -> Result<Vec<LoweredFunction>, PythonError> {
    // `None` is the builtin, which is what every caller wanted until a pack
    // could be supplied. Spelling the default in the type rather than in a
    // second entry point keeps one lowering path: a supplied pack is not a
    // different mode, it is a different table.
    let pack = match pack {
        Some(supplied) => supplied,
        None => builtin_pack(),
    };
    let (module, index) = parse_guarded(path, source)?;
    // Which names this module binds for itself, computed once. A signature pack
    // is keyed by *name*, and a module that writes `def isinstance(...)` is not
    // calling the builtin - see `SignaturePack` for the whole caveat and for
    // what this does not cover.
    //
    // Computed before the facts below rather than after, because `LAN-127`'s
    // field kinds need it: `self.rows = list()` is a list only if `list` still
    // means the builtin.
    let module_bound = bindings_of(&module);
    // `LAN-116`: which methods a subclass in this module redefines.
    let facts = ModuleFacts {
        overridden: overridden_in_module(module.iter()),
        stores: store_facts(module.iter(), module_bound.as_ref()),
        imports: imports_of(&module),
        functions: module_functions_of(&module),
    };
    // What an annotation may read as `typing`'s spelling of a builtin. Computed
    // once per module, from the same walk as `module_bound`. `LAN-106`.
    let typing = TypingNames::of(&module);
    // `None` means "this scope binds names this pass could not enumerate", and
    // it disqualifies every signature rather than being silently treated as an
    // empty set.
    let mut lowered = Vec::new();
    for statement in &module {
        for definition in Definition::all_of(statement, source, &typing, trust) {
            lowered.push(lower_function(
                path,
                &index,
                definition,
                module_bound.as_ref(),
                pack,
                siblings,
                &facts,
            ));
        }
    }
    Ok(lowered)
}

/// The parts of a top-level definition that translating it depends on.
///
/// # Why a borrowed view and not two code paths
///
/// `def` and `async def` are two node types in the parser -
/// [`ast::StmtFunctionDef`] and [`ast::StmtAsyncFunctionDef`] - carrying
/// field-for-field the same thing, and nothing below this point has any reason
/// to know which it was handed: parameters are annotated the same way, the body
/// holds the same statements, and `async` describes how the function is
/// *called* rather than what its body costs. Every async-flavoured construct
/// that does cost something different - `await`, `async for`, `async with` -
/// is already refused where it stands, by the statement and expression arms
/// that a plain `def` reaches too.
///
/// `LAN-93` was that the module walk matched only the first of the two, so an
/// `async def` produced no [`LoweredFunction`]: not refused, not holed, not in
/// the coverage denominator. Reaching both by duplicating [`lower_function`],
/// [`integer_names`], [`integer_parameters`] and [`collection_parameters`]
/// would fix the count and leave four pairs of functions to drift apart - and
/// the copy that drifted would be the async one, which is the one nobody reads.
/// One view, constructed once, keeps a single body of logic.
///
/// Borrowed and [`Copy`]: the AST stays the sole owner of every part, and
/// building one of these costs nothing.
///
/// # A method is a definition too - `LAN-104`
///
/// `lower_module` used to hand over only the definitions in `module.body`, and
/// a `ClassDef` is not one, so a method was never a [`LoweredFunction`]: not
/// refused, not holed, not in the coverage denominator - the silence `LAN-93`
/// closed for `async def`, one nesting level down. Measured on the typed
/// corpus, that was 35,413 methods against 7,790 module-level functions, and
/// 69% of the loops. [`Definition::all_of`] yields each `def` directly inside
/// a module-level class, carrying the class's name so a report says
/// `Class.method`.
///
/// A method body is a function body and the same translator runs over it.
/// Nothing is claimed about `self`: it is an unannotated parameter, reads of
/// `self.x` are `Attribute` refusals and stores are `complex-assignment-target`
/// refusals, exactly as for any other object parameter. A decorator changes
/// how the function is *called*, not what its body costs, so `@classmethod`,
/// `@staticmethod` and `@property` are lowered as any method is.
///
/// # What a method does not see
///
/// A name bound in the **class body** is not visible inside a method as a bare
/// name - Python resolves `isinstance(x, int)` in a method against the module
/// and the builtins, never against a class attribute of that name - so the
/// class body's bindings do **not** join the shadowing set. The module's do,
/// and the method's own do, as for any function.
///
/// # What stays out
///
/// A `def` nested inside a function, and a class nested inside a function or
/// another class. Both are reached only through a scope this walk does not
/// enter, and a test pins that the omission is a decision.
#[derive(Clone, Copy)]
struct Definition<'a> {
    /// The name as written.
    name: &'a str,
    /// The class this is a method of, if any. `None` for a module-level
    /// function.
    class: Option<&'a str>,
    /// That class's body, for a method. A parameter annotation is evaluated in
    /// the class scope, so what the body binds can change what it means; see
    /// [`annotation_is_collection`].
    class_body: Option<&'a [Stmt]>,
    /// What the module binds only to `typing`. See [`TypingNames`].
    typing: &'a TypingNames,
    /// Which annotations this run reads a length from. See
    /// [`lower_module_with`].
    trust: AnnotationTrust,
    /// The parameter list, which is where `int` and collection annotations are
    /// read from.
    args: &'a ast::Parameters,
    /// The statements to translate.
    body: &'a [Stmt],
    /// The decorators, as written. `@staticmethod` and `@classmethod` say the
    /// first parameter is not an instance, which a store on it depends on
    /// (`LAN-120`).
    decorators: &'a [ast::Decorator],
    /// The extent of the **whole statement**. For an `async def` that starts at
    /// the `async` keyword, not at the `def` five characters later, so a report
    /// points at the line as the reader sees it.
    range: TextRange,
}

impl<'a> Definition<'a> {
    /// The definition `statement` is, or `None` if it is not one.
    ///
    /// Both arms live here, together, deliberately: this function is the only
    /// place that decides what counts as a top-level function, so a node type
    /// missing from it is missing from the denominator and says nothing about
    /// itself anywhere in the output. That silence is the whole of `LAN-93`.
    fn of(
        statement: &'a Stmt,
        source: &str,
        typing: &'a TypingNames,
        trust: AnnotationTrust,
    ) -> Option<Self> {
        match statement {
            Stmt::FunctionDef(function) => Some(Self {
                name: function.name.as_str(),
                class: None,
                class_body: None,
                typing,
                trust,
                args: function.parameters.as_ref(),
                body: &function.body,
                decorators: &function.decorator_list,
                // Not `function.range`: that starts at the first decorator.
                // See `syntax::definition_keyword`.
                range: crate::syntax::definition_keyword(
                    source,
                    function.range,
                    &function.decorator_list,
                ),
            }),
            _ => None,
        }
    }

    /// Every definition a module-level `statement` holds: the function it is,
    /// or the methods of the class it is. See the type's doc for `LAN-104`.
    fn all_of(
        statement: &'a Stmt,
        source: &str,
        typing: &'a TypingNames,
        trust: AnnotationTrust,
    ) -> Vec<Self> {
        if let Some(function) = Self::of(statement, source, typing, trust) {
            return vec![function];
        }
        let Stmt::ClassDef(class) = statement else {
            return Vec::new();
        };
        class
            .body
            .iter()
            .filter_map(|member| Self::of(member, source, typing, trust))
            .map(|method| Self {
                class: Some(class.name.as_str()),
                class_body: Some(&class.body),
                ..method
            })
            .collect()
    }

    /// The name a report uses: `Class.method` for a method, the bare name
    /// otherwise.
    fn qualified_name(&self) -> String {
        match self.class {
            Some(class) => format!("{class}.{}", self.name),
            None => self.name.to_owned(),
        }
    }
}

impl Ranged for Definition<'_> {
    fn range(&self) -> TextRange {
        self.range
    }
}

/// Translates one `def` or `async def`.
fn lower_function(
    path: &Path,
    index: &LineIndex,
    function: Definition<'_>,
    module_bound: Option<&BTreeSet<String>>,
    pack: &SignaturePack,
    siblings: Option<&Siblings>,
    facts: &ModuleFacts,
) -> LoweredFunction {
    // The receiver a sibling call is spelled on: a method's first parameter,
    // whatever it is called. A module-level function has none, so no
    // `x.m()` in it can be a sibling call.
    let parameters = parameter_names(function);
    let receiver = function.class.and_then(|_| parameters.first().cloned());
    // Whether that receiver is an instance. `@staticmethod` and `@classmethod`
    // make it something else, and a store on it is then not a store on an
    // instance of the class (`LAN-120`).
    let instance_method =
        function.class.is_some() && !function.decorators.iter().any(is_static_or_class);
    let integers = integer_names(function);
    let name = function.qualified_name();
    let class = function.class.map(str::to_owned);
    let location = position(path, index, &function);
    let origin = origin_of(path, index, &function);

    let collection_params = collection_parameters(function);
    // `LAN-134`: the receivers a *resolvable* method row may match, which is a
    // strictly narrower set than the one below. A protocol annotation is good
    // enough to trust a `__len__` (`LAN-106`) and not good enough to price a
    // method: on `MutableSequence` the `append` is user code of unknown cost,
    // and a row resolving there would publish a bound the program exceeds.
    let concrete_collections: BTreeSet<String> = collection_params
        .iter()
        .filter(|(_, trust)| *trust == Trust::ConcreteType)
        .map(|(name, _)| name.clone())
        .collect();
    let collections: BTreeSet<String> = collection_params
        .into_iter()
        .map(|(name, _)| name)
        .collect();

    // A collection parameter contributes its **length** rather than itself: the
    // fragment has no value for a list, and the length is the only thing about
    // one that a cost can be a function of. `LAN-89`.
    let params: Vec<VarName> = integer_parameters(function)
        .into_iter()
        .map(VarName::new)
        .chain(
            collection_parameters(function)
                .iter()
                .map(|(name, _)| length_var(name)),
        )
        .collect();

    let mut builder = SourceProgramBuilder::new(name.clone(), origin, params);
    // A length is a property of an object, not a value bound to a name: a
    // `property` getter or a `__getitem__` is free to call `items.append(...)`,
    // so foreign code changes what `len(items)` denotes without rebinding
    // anything. An integer parameter cannot be moved that way. Core needs the
    // difference to decide what survives a read; see
    // `landav_its::SourceProgram::is_volatile`.
    // A length admitted on a *protocol* is recorded besides, because the bound
    // that mentions it is complete and rests on a premise nothing checked: a
    // `Sequence`'s `__len__` and its `__iter__` are both user code. `LAN-106`.
    for (collection, trust) in collection_parameters(function) {
        let length = length_var(&collection);
        builder.mark_volatile(length.clone());
        if trust == Trust::Protocol {
            builder.mark_protocol_length(length);
        }
    }

    // Every name that is bound anywhere this call site can see it: the module's
    // own bindings, this function's parameters, and everything its body binds.
    // A callee found here gets no signature, whatever the pack says.
    // What the body binds, on its own: a parameter never named here still
    // holds what the caller passed, which is what lets a method row match its
    // receiver (`LAN-103`). `None` when the body could not be enumerated, and
    // that refuses every receiver, as it refuses every callee below.
    let rebound = bindings_of(function.body);
    let shadowed = module_bound
        .zip(rebound.clone())
        .map(|(module_names, mut names)| {
            names.extend(module_names.iter().cloned());
            names.extend(parameter_names(function));
            names
        });

    let mut translator = Translator {
        path,
        index,
        builder,
        integers,
        collections,
        concrete_collections,
        lengths_read: BTreeSet::new(),
        shadowed,
        rebound,
        pack,
        class: function.class,
        receiver,
        instance_method,
        collection_fields: BTreeSet::new(),
        stores: &facts.stores,
        imports: &facts.imports,
        module_functions: &facts.functions,
        parameters: &parameters,
        siblings,
        composed: Vec::new(),
        walks: 0,
        discarding: false,
        value_discarded: false,
        truth_test: false,
    };
    let body = translator.block(function.body);
    for length in &translator.lengths_read {
        translator.builder.mark_length_read(length.clone());
    }
    // In index order, so every `DeclaredCost::Composed(i)` on a node resolves
    // to the bound that was handed index `i`.
    for composed in std::mem::take(&mut translator.composed) {
        translator.builder.compose(composed);
    }
    let program = translator.builder.build(body);

    let overridden_in_module = facts.overridden.contains(&name);
    let collection_fields = translator.collection_fields.into_iter().collect();
    let declared = crate::cost_contract::declared_cost(function.decorators);
    LoweredFunction::new(
        name,
        class,
        location,
        program,
        parameters,
        overridden_in_module,
        collection_fields,
    )
    .with_declaration(declared)
    .with_body(crate::body::Body::of(function.body))
}

// ---------------------------------------------------------------------------
// the signature pack, and the names that disqualify it
// ---------------------------------------------------------------------------

/// The OSS builtin signature pack, read once.
///
/// Parsed lazily rather than per module: `lower_module` runs once per file and
/// a corpus is thousands of files, so re-reading the same TOML each time would
/// be the analysis's own hot loop.
///
/// A pack that fails to parse yields an **empty** pack rather than a panic, and
/// an empty pack resolves nothing: every call stays the hole it was before this
/// ticket. Failing closed is the only failure mode available to a library that
/// may not abort, and it is the right one - the cost of a broken pack is lost
/// coverage, never an unsound bound. `landav-fdk`'s own tests keep the shipped
/// file parsing.
pub(crate) fn builtin_pack() -> &'static SignaturePack {
    static PACK: OnceLock<SignaturePack> = OnceLock::new();
    PACK.get_or_init(|| SignaturePack::builtin().unwrap_or_default())
}

/// The declaration a resolvable signature makes about a call site.
fn effect_of(row: &Signature) -> DeclaredEffect {
    DeclaredEffect::new(row.cost.steps(), row.rebinds_locals, row.mutates_arguments)
}

/// Every name a parameter list binds.
fn parameter_names(function: Definition<'_>) -> Vec<String> {
    let arguments = function.args;
    arguments
        .posonlyargs
        .iter()
        .chain(arguments.args.iter())
        .chain(arguments.kwonlyargs.iter())
        .map(|parameter| parameter.parameter.name.to_string())
        .chain(
            arguments
                .vararg
                .iter()
                .chain(arguments.kwarg.iter())
                .map(|parameter| parameter.name.to_string()),
        )
        .collect()
}

/// How one binding site binds its name.
///
/// [`bindings_of`] needs only *whether* a name is bound, which is what the
/// signature pack's shadowing rule asks. Recognising `typing.List` as `list`
/// needs *how*: a name qualifies only if every one of its bindings is the
/// `typing` import, and a `class List:` or a `List = something` anywhere in
/// scope disqualifies it. Both answers come from [`binding_sites`], so the two
/// consumers cannot come to disagree about which statements bind what.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Binding {
    /// `from typing import List`, or `... as L`: a `typing` spelling of one of
    /// [`SIZED_BUILTINS`]. See [`typing_sized_alias`].
    SizedTypingAlias,
    /// `from typing import Sequence`, or from `collections.abc`: an abstract
    /// type that guarantees `__len__`. See [`SIZED_PROTOCOLS`].
    SizedProtocol,
    /// `import typing`, or `import typing as t`.
    TypingModule,
    /// `import collections.abc as abc`: bound to `collections.abc` itself.
    AbcModule,
    /// `import collections`, or `import collections.abc`, which binds
    /// `collections`. Reached as `collections.abc.Sequence`.
    CollectionsModule,
    /// Anything else.
    Other,
}

/// The names a scope binds, or `None` if it binds names this pass cannot
/// enumerate.
///
/// A thin reading of [`binding_sites`]; see it for what counts as a binding.
fn bindings_of(statements: &[Stmt]) -> Option<BTreeSet<String>> {
    let mut names = BTreeSet::new();
    binding_sites(statements, &mut |name, _| {
        names.insert(name);
    })
    .then_some(names)
}

/// Report each target-bound name as an ordinary binding.
fn report_targets(target: &Expr, report: &mut dyn FnMut(String, Binding)) {
    let mut names = BTreeSet::new();
    collect_target_names(target, &mut names);
    for name in names {
        report(name, Binding::Other);
    }
}

/// Every binding site in a scope, with how it binds, or `false` if the scope
/// binds names this pass cannot enumerate.
///
/// Every name `statements` bind **in their own scope**.
///
/// # What this is for
///
/// A signature pack is keyed by callee name, and matching by name is unsound
/// the moment a name means something else. `def isinstance(x, t): ...`,
/// `from mymod import isinstance` and `isinstance = my_check` all rebind it, and
/// a pack that resolved the call anyway would be publishing a bounded cost for
/// code it has never seen. This is the set that disqualifies a row - see
/// [`landav_fdk::SignaturePack`], where the whole caveat is written including
/// the one case this cannot catch.
///
/// # Why it does not descend into a nested definition
///
/// A nested `def` or `class` binds its own *name* in this scope, and that name
/// is recorded. What its body binds is local to it and cannot change what a name
/// means out here, so descending would over-refuse for no soundness gain. Every
/// other block - `if`, `for`, `while`, `with`, `try` - shares this scope and is
/// descended into.
///
/// # Deliberately over-approximate
///
/// A name bound on one branch of an `if` counts as bound. Being wrong in this
/// direction costs a signature and nothing else.
fn binding_sites(statements: &[Stmt], report: &mut dyn FnMut(String, Binding)) -> bool {
    let mut work: Vec<&Stmt> = statements.iter().rev().collect();
    while let Some(statement) = work.pop() {
        match statement {
            Stmt::Assign(assign) => {
                for target in &assign.targets {
                    report_targets(target, report);
                }
            }
            Stmt::AnnAssign(assign) => report_targets(&assign.target, report),
            Stmt::AugAssign(assign) => report_targets(&assign.target, report),
            Stmt::FunctionDef(node) => {
                report(node.name.to_string(), Binding::Other);
            }
            Stmt::ClassDef(node) => {
                report(node.name.to_string(), Binding::Other);
            }
            Stmt::Import(node) => {
                for alias in &node.names {
                    // `import a.b` binds `a`; `import a.b as c` binds `c`.
                    let bound = alias.asname.as_ref().map_or_else(
                        || {
                            alias
                                .name
                                .split('.')
                                .next()
                                .unwrap_or(alias.name.as_str())
                                .to_owned()
                        },
                        |name| name.to_string(),
                    );
                    let how = match alias.name.as_str() {
                        "typing" => Binding::TypingModule,
                        // `import collections.abc as abc` binds `abc` to the
                        // module itself; without an alias it binds
                        // `collections`, which is reached one attribute deeper.
                        "collections.abc" if alias.asname.is_some() => Binding::AbcModule,
                        "collections.abc" | "collections" => Binding::CollectionsModule,
                        _ => Binding::Other,
                    };
                    report(bound, how);
                }
            }
            Stmt::ImportFrom(node) => {
                // Only an absolute `from typing import ...`: a relative
                // `from .typing import List` names a module of this package
                // that happens to be called `typing`.
                let absolute = node.level == 0;
                let module = node
                    .module
                    .as_ref()
                    .map(ruff_python_ast::Identifier::as_str);
                let from_typing = absolute && module == Some("typing");
                // A sized protocol has two homes, and `collections.abc` is the
                // one PEP 585 steers new code towards.
                let from_protocol_home =
                    absolute && matches!(module, Some("typing" | "collections.abc"));
                for alias in &node.names {
                    // `from m import *` binds names this pass cannot enumerate.
                    // Recorded as the residual risk in `SignaturePack` rather
                    // than guessed at here.
                    let bound = alias
                        .asname
                        .as_ref()
                        .map_or_else(|| alias.name.to_string(), |name| name.to_string());
                    let how = if from_typing && typing_sized_alias(alias.name.as_str()).is_some() {
                        Binding::SizedTypingAlias
                    } else if from_protocol_home && SIZED_PROTOCOLS.contains(&alias.name.as_str()) {
                        Binding::SizedProtocol
                    } else {
                        Binding::Other
                    };
                    report(bound, how);
                }
            }
            // Jupyter magic binds nothing this pass can enumerate, and
            // cannot reach a module parse anyway.
            Stmt::IpyEscapeCommand(_) => {}
            Stmt::Global(node) => node
                .names
                .iter()
                .for_each(|name| report(name.to_string(), Binding::Other)),
            Stmt::Nonlocal(node) => node
                .names
                .iter()
                .for_each(|name| report(name.to_string(), Binding::Other)),
            Stmt::For(node) => {
                report_targets(&node.target, report);
                work.extend(node.body.iter().chain(node.orelse.iter()));
            }
            Stmt::While(node) => work.extend(node.body.iter().chain(node.orelse.iter())),
            Stmt::If(node) => work.extend(
                node.body.iter().chain(
                    node.elif_else_clauses
                        .iter()
                        .flat_map(|clause| clause.body.iter()),
                ),
            ),
            Stmt::With(node) => {
                for item in &node.items {
                    if let Some(target) = &item.optional_vars {
                        report_targets(target, report);
                    }
                }
                work.extend(node.body.iter());
            }
            Stmt::Try(node) => {
                for handler in &node.handlers {
                    let ast::ExceptHandler::ExceptHandler(clause) = handler;
                    if let Some(name) = &clause.name {
                        report(name.to_string(), Binding::Other);
                    }
                    work.extend(clause.body.iter());
                }
                work.extend(
                    node.body
                        .iter()
                        .chain(node.orelse.iter())
                        .chain(node.finalbody.iter()),
                );
            }
            // A `case` pattern binds capture names, and enumerating them needs
            // the pattern grammar this pass does not walk. Rather than guess,
            // the whole scope answers "names I could not enumerate", which
            // disqualifies every signature in it. `match` is refused as a
            // construct anyway, so the coverage this costs is a function that
            // was already blocked.
            Stmt::Match(_) => return false,
            Stmt::TypeAlias(node) => report_targets(&node.name, report),
            Stmt::Return(_)
            | Stmt::Delete(_)
            | Stmt::Raise(_)
            | Stmt::Assert(_)
            | Stmt::Expr(_)
            | Stmt::Pass(_)
            | Stmt::Break(_)
            | Stmt::Continue(_) => {}
        }
    }
    true
}

/// Every plain name an assignment target binds, through tuples and stars.
fn collect_target_names(target: &Expr, names: &mut BTreeSet<String>) {
    let mut work = vec![target];
    while let Some(node) = work.pop() {
        match node {
            Expr::Name(name) => {
                names.insert(name.id.to_string());
            }
            Expr::Tuple(tuple) => work.extend(tuple.elts.iter()),
            Expr::List(list) => work.extend(list.elts.iter()),
            Expr::Starred(starred) => work.push(starred.value.as_ref()),
            // `obj.field = ...` and `table[k] = ...` bind no name.
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// which names are integers
// ---------------------------------------------------------------------------

/// The parameters annotated `int`, in declaration order.
fn integer_parameters(function: Definition<'_>) -> Vec<String> {
    let arguments = function.args;
    arguments
        .posonlyargs
        .iter()
        .chain(arguments.args.iter())
        .filter(|parameter| annotation_is_int(parameter.parameter.annotation.as_deref()))
        .map(|parameter| parameter.parameter.name.to_string())
        .collect()
}

/// Whether an annotation says `int`.
///
/// Only the bare name. `Optional[int]` admits `None`, `bool` is a subtype whose
/// arithmetic agrees but whose `Optional` does not, and a string annotation is
/// a forward reference this crate does not resolve. Each of those could be
/// accepted later; none may be assumed now.
fn annotation_is_int(annotation: Option<&Expr>) -> bool {
    matches!(annotation, Some(Expr::Name(name)) if name.id.as_str() == "int")
}

/// The builtin types whose `len` counts exactly the values `for` walks.
///
/// The equality is the point. `len` and iteration have to agree, or a loop
/// counted by the length runs a different number of times than the bound says.
/// For each of these Python guarantees they do: a `dict` iterates its keys and
/// there are `len(d)` of them, a `str` iterates its characters and there are
/// `len(s)` of them.
///
/// Deliberately absent: `Iterable`, `Iterator`, `Generator` and `Sequence`. The
/// first three need not have a `len` at all and iterating one may consume it;
/// `Sequence` is a protocol any user class may claim, and its `__len__` and
/// `__iter__` are two methods that need not agree.
const SIZED_BUILTINS: [&str; 7] = ["list", "tuple", "set", "frozenset", "dict", "str", "bytes"];

/// `typing`'s spellings of [`SIZED_BUILTINS`], and the builtin each one is.
///
/// `LAN-106`. `typing.List[str]` *is* `list[str]`: PEP 585 made the lowercase
/// spelling subscriptable and deprecated these, and nothing else changed. So
/// recognising them adds no trust the frontend does not already place in the
/// lowercase name - see [`annotation_is_collection`] - and measured on the typed
/// corpus, 28 loops iterate a parameter annotated with one, 8 of which survive
/// to a bound.
///
/// Deliberately **not** the abstract types. `Sequence`, `Collection` and
/// `Mapping` are not builtins under another name: `len()` on one calls a user
/// `__len__`, which a broken implementation can make disagree with how many
/// times a `for` runs, and CPython guarantees that agreement only for the
/// concrete builtins. Admitting them is a weaker trust and is `LAN-106`'s
/// second half, a decision rather than a gap.
const TYPING_SIZED_ALIASES: [(&str, &str); 6] = [
    ("List", "list"),
    ("Tuple", "tuple"),
    ("Set", "set"),
    ("FrozenSet", "frozenset"),
    ("Dict", "dict"),
    ("Text", "str"),
];

/// The abstract types that guarantee `__len__`, from `typing` or
/// `collections.abc`.
///
/// `LAN-106` tier 2, and a **weaker trust** than [`TYPING_SIZED_ALIASES`],
/// recorded rather than hidden - see
/// [`landav_its::SourceProgram::rests_on_a_protocol`]. For a `list` CPython
/// guarantees that iterating yields exactly `len` items. For a `Sequence` both
/// sides are user code, and a class whose `__iter__` outruns its `__len__`
/// makes a bound derived from the length exceedable. Admitted because violating
/// it means contradicting the protocol the class itself declares, and because
/// the premise is now reported and can be switched off.
///
/// Deliberately absent: `Iterable`, `Iterator`, `Generator` and `Reversible`,
/// none of which promises `__len__` at all. 140 typed-corpus loops iterate an
/// `Iterable` parameter and stay uncounted, correctly.
const SIZED_PROTOCOLS: [&str; 11] = [
    "Sequence",
    "MutableSequence",
    "Collection",
    "Mapping",
    "MutableMapping",
    "AbstractSet",
    "MutableSet",
    "KeysView",
    "ValuesView",
    "ItemsView",
    "Sized",
];

/// The builtin a `typing` name stands for, if it is one of [`SIZED_BUILTINS`].
fn typing_sized_alias(name: &str) -> Option<&'static str> {
    TYPING_SIZED_ALIASES
        .iter()
        .find(|(alias, _)| *alias == name)
        .map(|(_, builtin)| *builtin)
}

/// The names a module binds **only** to `typing`, as an annotation sees them.
///
/// A name qualifies only if *every* binding of it in the module is the `typing`
/// import. `from typing import List` then `class List: ...`, or a second
/// `from mymodels import List`, leaves `List` meaning something else by the
/// time an annotation reads it, and is not admitted. That is why this is read
/// from [`binding_sites`] - the same walk the signature pack's shadowing rule
/// uses - rather than from the import statements alone.
///
/// A scope whose bindings cannot be enumerated admits nothing, which costs
/// coverage and never soundness.
#[derive(Debug, Default)]
struct TypingNames {
    /// Bound only to a sized alias: `List`, or `L` for `from typing import List as L`.
    aliases: BTreeSet<String>,
    /// Bound only to a sized protocol: `Sequence`, from either home.
    protocols: BTreeSet<String>,
    /// Bound only to the `typing` module: `typing`, or `t` for `import typing as t`.
    modules: BTreeSet<String>,
    /// Bound only to `collections.abc`: `abc` for `import collections.abc as abc`.
    abc_modules: BTreeSet<String>,
    /// Bound only to `collections`, reached as `collections.abc.Sequence`.
    collections_modules: BTreeSet<String>,
}

impl TypingNames {
    /// What `statements` bind only to `typing`.
    fn of(statements: &[Stmt]) -> Self {
        let mut how: BTreeMap<String, BTreeSet<Binding>> = BTreeMap::new();
        let enumerable = binding_sites(statements, &mut |name, binding| {
            how.entry(name).or_default().insert(binding);
        });
        if !enumerable {
            return Self::default();
        }
        let only = |wanted: Binding| {
            how.iter()
                .filter(|(_, bindings)| bindings.len() == 1 && bindings.contains(&wanted))
                .map(|(name, _)| name.clone())
                .collect()
        };
        Self {
            aliases: only(Binding::SizedTypingAlias),
            protocols: only(Binding::SizedProtocol),
            modules: only(Binding::TypingModule),
            abc_modules: only(Binding::AbcModule),
            collections_modules: only(Binding::CollectionsModule),
        }
    }
}

/// Whether an annotation names a builtin collection whose length bounds
/// iteration over it.
///
/// Accepts the bare name and the subscripted form, so `list` and `list[int]`
/// are both collections - the element type says nothing about how many there
/// are, which is the only question here.
///
/// This trusts the annotation exactly as far as [`annotation_is_int`] trusts
/// `int`: Python does not enforce either at runtime, and a frontend that
/// declines to trust annotations has nothing left to reason from.
///
/// # `typing`'s spellings - `LAN-106`
///
/// `List[int]` after `from typing import List`, and `typing.List[int]` or
/// `t.List[int]` after `import typing [as t]`, are the same builtin under an
/// older name, and are admitted on the same trust. See [`TYPING_SIZED_ALIASES`]
/// for why the abstract collection types are not.
///
/// The name has to be `typing`'s where the annotation is read. `class_bound`
/// is the enclosing class body's bindings, for a method: a parameter annotation
/// is evaluated in the **class** scope when the `def` runs, so a class that
/// binds `List` for itself has changed what the annotation means. That is the
/// opposite of what `LAN-104` found for a bare name in a method *body*, which
/// skips the class scope; annotations are the one place it does not.
fn annotation_collection_trust(
    annotation: Option<&Expr>,
    typing: &TypingNames,
    class_bound: &ClassBound,
) -> Option<Trust> {
    // `list[int]`, `dict[str, int]`, `List[int]`, `typing.List[int]` - the
    // value is what is subscripted, and the element type says nothing about how
    // many there are.
    let named = match annotation {
        Some(Expr::Subscript(subscript)) => subscript.value.as_ref(),
        Some(other) => other,
        None => return None,
    };
    match named {
        Expr::Name(name) => {
            let name = name.id.as_str();
            if SIZED_BUILTINS.contains(&name) {
                return Some(Trust::ConcreteType);
            }
            if class_bound.binds(name) {
                return None;
            }
            if typing.aliases.contains(name) {
                return Some(Trust::ConcreteType);
            }
            typing.protocols.contains(name).then_some(Trust::Protocol)
        }
        // `typing.List`, `abc.Sequence`, and `collections.abc.Sequence`.
        Expr::Attribute(attribute) => {
            let member = attribute.attr.as_str();
            match attribute.value.as_ref() {
                Expr::Name(module) => {
                    let module = module.id.as_str();
                    if class_bound.binds(module) {
                        return None;
                    }
                    if typing.modules.contains(module) {
                        if typing_sized_alias(member).is_some() {
                            return Some(Trust::ConcreteType);
                        }
                        return SIZED_PROTOCOLS.contains(&member).then_some(Trust::Protocol);
                    }
                    (typing.abc_modules.contains(module) && SIZED_PROTOCOLS.contains(&member))
                        .then_some(Trust::Protocol)
                }
                // `collections.abc.Sequence`: the module name is one attribute
                // deeper, because `import collections.abc` binds `collections`.
                Expr::Attribute(inner) => match inner.value.as_ref() {
                    Expr::Name(root) => {
                        let root = root.id.as_str();
                        (inner.attr.as_str() == "abc"
                            && typing.collections_modules.contains(root)
                            && !class_bound.binds(root)
                            && SIZED_PROTOCOLS.contains(&member))
                        .then_some(Trust::Protocol)
                    }
                    _ => None,
                },
                _ => None,
            }
        }
        _ => None,
    }
}

/// Which annotations a run will read a collection's length from.
///
/// See [`lower_module_with`], where the argument lives.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum AnnotationTrust {
    /// Concrete builtin collections only: `list`, `dict`, and `typing`'s names
    /// for the same types. Iterating one yields exactly `len` items, and
    /// CPython is what guarantees it.
    ConcreteOnly,
    /// Those, and the abstract types that promise `__len__` - `Sequence`,
    /// `Mapping`. The default, and the weaker premise.
    #[default]
    Protocols,
}

impl core::str::FromStr for AnnotationTrust {
    type Err = String;

    fn from_str(name: &str) -> Result<Self, Self::Err> {
        match name {
            "concrete" => Ok(Self::ConcreteOnly),
            "protocol" => Ok(Self::Protocols),
            other => Err(format!(
                "expected `concrete` or `protocol`, not `{other}`. `protocol` is the \
                 default and reads a length from an abstract type such as `Sequence`; \
                 `concrete` reads one only from a builtin, so a run can be repeated \
                 without the weaker premise and the two compared"
            )),
        }
    }
}

impl core::fmt::Display for AnnotationTrust {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::ConcreteOnly => "concrete",
            Self::Protocols => "protocol",
        })
    }
}

/// What a collection parameter's length is taken on trust from.
///
/// See [`landav_its::SourceProgram::rests_on_a_protocol`] for why the two are
/// not the same claim and why the weaker one is recorded.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Trust {
    /// A concrete builtin - `list`, or `typing.List`, which is the same type.
    /// CPython guarantees iterating it yields exactly `len` items.
    ConcreteType,
    /// An abstract type that promises `__len__` - `Sequence`, `Mapping`. Both
    /// the length and the iteration are user code, and a class that implements
    /// them inconsistently makes a bound derived from the length exceedable.
    Protocol,
}

/// The names a method's enclosing class body binds, for the annotation check.
///
/// Three states rather than an `Option`, because "not a method" and "a class
/// body whose bindings cannot be enumerated" are opposite answers: the first
/// shadows nothing, the second may shadow anything.
enum ClassBound {
    /// A module-level function: no class scope to shadow anything.
    NotAMethod,
    /// A method, and the names its class body binds.
    Binds(BTreeSet<String>),
    /// A method whose class body binds names this pass cannot enumerate.
    Unknown,
}

impl ClassBound {
    /// For `function`, from its class body if it has one.
    fn of(function: Definition<'_>) -> Self {
        match function.class_body {
            None => Self::NotAMethod,
            Some(body) => bindings_of(body).map_or(Self::Unknown, Self::Binds),
        }
    }

    /// Whether the class scope may rebind `name`.
    fn binds(&self, name: &str) -> bool {
        match self {
            Self::NotAMethod => false,
            Self::Binds(names) => names.contains(name),
            Self::Unknown => true,
        }
    }
}

/// The parameters annotated with a sized builtin collection, in declaration
/// order.
///
/// # A parameter a loop or a `with` rebinds is not one
///
/// `items: list` rebound by `for items in rows:` holds, inside and after that
/// loop, whatever `rows` yielded - and the length the caller supplied is not a
/// fact about it any more. The program records no such binding: a collection
/// walk counts on a synthetic counter and binds its target to nothing (see
/// [`Translator::walk_collection`]), and a `with ... as items` is the same.
/// So `len(items)` stayed readable across them, and a loop over `items` below
/// counted by the caller's length. `LAN-101`: such a parameter has no length
/// variable at all, so nothing downstream can read one.
///
/// # A parameter an *assignment* rebinds still is one
///
/// Deliberately, and measured. `items = []` is a refused binding carrying
/// `LAN-100`'s write set - `items` and `len(items)` both, see
/// [`Translator::rebound_names`] - so the length is forgotten exactly where
/// the program changes it, and a loop over `items` *above* the assignment is
/// still counted. Excluding assignments here as well was tried and cost three
/// of the typed corpus's fifty counted loops, in functions that rebind the
/// parameter after or inside the loop, for no soundness gain. The rule is:
/// a rebinding the program records at a statement is handled there; one it
/// does not record is handled by never declaring the length.
///
/// The walk does not descend into a nested `def` - a binding there is that
/// scope's, not this one's - and a body it cannot enumerate (`match`)
/// disqualifies every parameter, which costs coverage and never soundness.
fn collection_parameters(function: Definition<'_>) -> Vec<(String, Trust)> {
    let arguments = function.args;
    let class_bound = ClassBound::of(function);
    let rebound = target_bindings_of(function.body);
    arguments
        .posonlyargs
        .iter()
        .chain(arguments.args.iter())
        .filter_map(|parameter| {
            let trust = annotation_collection_trust(
                parameter.parameter.annotation.as_deref(),
                function.typing,
                &class_bound,
            )?;
            // A run told to read only concrete types declines the weaker
            // premise outright, so the length never exists and no bound can
            // rest on it. `LAN-106`.
            if trust == Trust::Protocol && function.trust == AnnotationTrust::ConcreteOnly {
                return None;
            }
            Some((parameter.parameter.name.to_string(), trust))
        })
        .filter(|(name, _)| !rebound.as_ref().is_none_or(|names| names.contains(name)))
        .collect()
}

/// The bound variable standing for the length of collection parameter `name`.
///
/// Spelled `len(items)` because that is what the caller would write to compute
/// it, and because no Python identifier contains a parenthesis - so this can
/// never collide with a name the source could have bound. The same reasoning
/// `Hole` uses for `#hole0`.
/// The length variable for a walked collection, recorded as read.
fn walk_length(read: &mut BTreeSet<VarName>, collection: &str) -> VarName {
    let length = length_var(collection);
    read.insert(length.clone());
    length
}

fn length_var(name: &str) -> VarName {
    VarName::new(format!("len({name})"))
}

/// The names bound by a `for` target or a `with ... as` target anywhere in
/// `statements`, or `None` if a statement binds names this walk cannot read.
///
/// The subset of [`bindings_of`] that [`collection_parameters`] needs: the
/// binding forms the translated program does **not** record at a statement.
/// Same descent - every block that shares this scope, never a nested
/// definition - and the same answer for a `match`.
fn target_bindings_of(statements: &[Stmt]) -> Option<BTreeSet<String>> {
    let mut names = BTreeSet::new();
    let mut work: Vec<&Stmt> = statements.iter().rev().collect();
    while let Some(statement) = work.pop() {
        match statement {
            Stmt::For(node) => {
                collect_target_names(&node.target, &mut names);
                work.extend(node.body.iter().chain(node.orelse.iter()));
            }
            Stmt::With(node) => {
                for item in &node.items {
                    if let Some(target) = &item.optional_vars {
                        collect_target_names(target, &mut names);
                    }
                }
                work.extend(node.body.iter());
            }
            Stmt::While(node) => work.extend(node.body.iter().chain(node.orelse.iter())),
            Stmt::If(node) => work.extend(
                node.body.iter().chain(
                    node.elif_else_clauses
                        .iter()
                        .flat_map(|clause| clause.body.iter()),
                ),
            ),
            Stmt::Try(node) => {
                work.extend(node.body.iter());
                for handler in &node.handlers {
                    let ast::ExceptHandler::ExceptHandler(handler) = handler;
                    work.extend(handler.body.iter());
                }
                work.extend(node.orelse.iter().chain(node.finalbody.iter()));
            }
            Stmt::Match(_) => return None,
            // Every assignment form is a statement the program records with
            // its own write set; a nested definition is its own scope.
            _ => {}
        }
    }
    Some(names)
}

/// The names that provably hold integers throughout `function`.
///
/// A least fixed point: start with every assigned name plus the `int`
/// parameters, then repeatedly drop any name with an assignment whose
/// right-hand side is not an integer under the current set. Shrinking only, so
/// it terminates in at most as many rounds as there are names.
fn integer_names(function: Definition<'_>) -> BTreeSet<String> {
    let arguments = function.args;
    // A parameter without an `int` annotation can never be an integer,
    // whatever the body later assigns to it: it holds whatever the caller
    // passed on entry, and that is the value a loop guard would read.
    let unannotated: BTreeSet<String> = arguments
        .posonlyargs
        .iter()
        .chain(arguments.args.iter())
        .chain(arguments.kwonlyargs.iter())
        .filter(|parameter| !annotation_is_int(parameter.parameter.annotation.as_deref()))
        .map(|parameter| parameter.parameter.name.to_string())
        .collect();

    let collections: BTreeSet<String> = collection_parameters(function)
        .into_iter()
        .map(|(name, _)| name)
        .collect();
    let mut candidates: BTreeSet<String> = integer_parameters(function).into_iter().collect();
    for statement in crate::syntax::stmt_tree(function.body) {
        for name in assigned_names(statement) {
            if !unannotated.contains(&name) {
                candidates.insert(name);
            }
        }
    }

    // Bounded by the number of candidates: each round either removes at least
    // one or stops.
    for _ in 0..=candidates.len() {
        let mut doomed: BTreeSet<String> = BTreeSet::new();
        for statement in crate::syntax::stmt_tree(function.body) {
            collect_non_integer_bindings(statement, &candidates, &collections, &mut doomed);
        }
        if doomed.is_empty() {
            break;
        }
        for name in doomed {
            candidates.remove(&name);
        }
    }
    candidates
}

/// Every name this statement binds.
fn assigned_names(statement: &Stmt) -> Vec<String> {
    let mut names = Vec::new();
    match statement {
        Stmt::Assign(assign) => {
            for target in &assign.targets {
                written_names(target, &mut names);
            }
        }
        Stmt::AugAssign(assign) => written_names(&assign.target, &mut names),
        Stmt::AnnAssign(assign) => written_names(&assign.target, &mut names),
        Stmt::For(loop_stmt) => written_names(&loop_stmt.target, &mut names),
        _ => {}
    }
    names
}

/// The names an assignment to `target` changes the meaning of.
///
/// # Why this is not every name the target mentions
///
/// `a[i] = 0` writes through `a` and **reads** `i`. Walking the whole target
/// expression cannot tell those apart, so it condemned the index alongside the
/// container - and when the index is a loop counter, condemning it makes the
/// counter a non-integer, which refuses the whole `for` statement, throws away
/// its body, and takes any loop nested inside that body out of the program with
/// it. Measured: 29 of the standard library's 166 `range` loops write through
/// their own counter, and every one of them was refused whole. The same write
/// with a literal index kept its count, which is the shape of the bug.
///
/// Condemning the container is right - the analysis cannot see what `a` holds
/// afterwards. Condemning the index is not: a read of a name proves nothing
/// about it either way.
fn written_names(target: &Expr, out: &mut Vec<String>) {
    match target {
        Expr::Name(name) => out.push(name.id.as_str().to_owned()),
        // The object whose state changes, never the index or the attribute.
        Expr::Subscript(subscript) => written_names(&subscript.value, out),
        Expr::Attribute(attribute) => written_names(&attribute.value, out),
        Expr::Tuple(tuple) => {
            for element in &tuple.elts {
                written_names(element, out);
            }
        }
        Expr::List(list) => {
            for element in &list.elts {
                written_names(element, out);
            }
        }
        Expr::Starred(starred) => written_names(&starred.value, out),
        // `f()[0] = 1` changes nothing this analysis names.
        _ => {}
    }
}

/// Adds any name this statement binds to a non-integer value.
fn collect_non_integer_bindings(
    statement: &Stmt,
    candidates: &BTreeSet<String>,
    collections: &BTreeSet<String>,
    doomed: &mut BTreeSet<String>,
) {
    let mut condemn = |target: &Expr| {
        let mut names = Vec::new();
        written_names(target, &mut names);
        for name in names {
            if candidates.contains(&name) {
                doomed.insert(name);
            }
        }
    };

    match statement {
        Stmt::Assign(assign) => {
            if !is_integer_expr(&assign.value, candidates, collections) {
                for target in &assign.targets {
                    condemn(target);
                }
            }
            // Tuple unpacking binds names to elements this pass cannot see
            // into, so it never establishes integrality.
            for target in &assign.targets {
                if !matches!(target, Expr::Name(_)) {
                    condemn(target);
                }
            }
        }
        Stmt::AugAssign(assign) => {
            let arithmetic = arith_of(&assign.op).is_some();
            if !arithmetic || !is_integer_expr(&assign.value, candidates, collections) {
                condemn(&assign.target);
            }
        }
        Stmt::AnnAssign(assign) => {
            if !annotation_is_int(Some(&assign.annotation)) {
                condemn(&assign.target);
            }
            if let Some(value) = &assign.value
                && !is_integer_expr(value, candidates, collections)
            {
                condemn(&assign.target);
            }
        }
        Stmt::For(loop_stmt)
            if range_arguments(&loop_stmt.iter).is_none_or(|args| {
                !args
                    .iter()
                    .all(|arg| is_integer_expr(arg, candidates, collections))
            }) =>
        {
            condemn(&loop_stmt.target);
        }
        _ => {}
    }
}

/// Whether an expression is certainly an integer under `candidates`.
///
/// Conservative in the safe direction throughout: an expression this cannot
/// prove integral is treated as non-integral, which costs coverage and never
/// soundness.
fn is_integer_expr(
    expr: &Expr,
    candidates: &BTreeSet<String>,
    collections: &BTreeSet<String>,
) -> bool {
    match expr {
        // `len(items)` is a natural number, so a name bound from it is an
        // integer and a `range` over it has an integer counter. `LAN-89`.
        Expr::Call(call) => length_of_collection(call, collections).is_some(),
        leaf if is_integral_literal(leaf) => true,
        Expr::Name(name) => candidates.contains(name.id.as_str()),
        Expr::BinOp(binary) => match binary.op {
            ast::Operator::Add | ast::Operator::Sub | ast::Operator::Mult => {
                is_integer_expr(&binary.left, candidates, collections)
                    && is_integer_expr(&binary.right, candidates, collections)
            }
            ast::Operator::Pow => {
                literal_exponent(&binary.right).is_some()
                    && is_integer_expr(&binary.left, candidates, collections)
            }
            // `//`, `%`, `<<` and `>>` over integers yield integers. This has
            // to agree with `build_expression`, and it is the *same* predicate
            // that decides both: proving `x = n // 2` binds an integer is what
            // stops `x` being condemned, and a condemned `x` refuses at the
            // binding, at every later read of it, and at the `for` line of any
            // range it appears in. Teaching the translation alone would leave
            // those three refusals standing. `LAN-91`.
            ast::Operator::FloorDiv
            | ast::Operator::Mod
            | ast::Operator::LShift
            | ast::Operator::RShift => approximation_of(binary, candidates, collections).is_some(),
            _ => false,
        },
        Expr::UnaryOp(unary) => {
            matches!(unary.op, ast::UnaryOp::USub | ast::UnaryOp::UAdd)
                && is_integer_expr(&unary.operand, candidates, collections)
        }
        // `a if c else b` is an integer when both arms are, whichever way the
        // test goes. Without this arm `x = a if c else b` never proves `x` an
        // integer, so the binding refuses as `non-integer-value` **on top of**
        // the conditional-expression refusal, and so does every later read of
        // `x` and every `range` mentioning it. Teaching the translation without
        // teaching this leaves two of the three refusals standing. `LAN-91`.
        //
        // It does not make the ternary's *value* available: nothing here claims
        // to know which arm ran, and `Translator::bind_expression` binds the
        // name inside a branch rather than to an expression.
        Expr::If(ternary) => {
            is_integer_expr(&ternary.body, candidates, collections)
                && is_integer_expr(&ternary.orelse, candidates, collections)
        }
        _ => false,
    }
}

/// The arguments of a `range(...)` call, or `None` if this is not one.
/// The collection parameter whose length this call computes, if it is one.
///
/// `len(items)` and nothing else: a keyword argument, a second argument, or an
/// argument that is not a bare name all mean this is some other call. `len` is
/// matched by name because the fragment has no way to know it was rebound, and
/// a module that shadows `len` is doing something this analysis cannot follow
/// anyway - the same trust the `int` annotation already gets.
fn length_of_collection(call: &ast::ExprCall, collections: &BTreeSet<String>) -> Option<String> {
    let Expr::Name(callee) = call.func.as_ref() else {
        return None;
    };
    if callee.id.as_str() != "len" || !call.arguments.keywords.is_empty() {
        return None;
    }
    let [Expr::Name(argument)] = call.arguments.args.as_slice() else {
        return None;
    };
    collections
        .contains(argument.id.as_str())
        .then(|| argument.id.to_string())
}

/// How many values a display iterates, and whether that count is exact.
///
/// # Only a display, and only some of them
///
/// | form | length | why |
/// |---|---|---|
/// | `[a, b, c]`, `(a, b, c)`, `'abc'`, `b'abc'` | exactly 3 | positional, nothing collapses |
/// | `{a, b, c}`, `{a: 1, b: 2}` | **at most** 3 | equal elements and equal keys collapse |
/// | `[*rest, 1]` | not known | `rest` contributes `len(rest)`, and this cannot see it |
/// | `[0] * n`, `a + b`, a comprehension | not known | not a display at all |
///
/// The set and dict rows are the reason this returns exactness rather than a
/// number. `{1, 1, 2}` writes three elements and iterates two, so counting three
/// is a sound upper bound and a **false** `Theta` - and `Theta` against `O` is a
/// distinction this codebase reports to its users. `[*rest, 1]` is the sharper
/// trap: it is an ordinary `Expr::List` with two elements, so "the trip count is
/// `elts.len()`" answers 2 for a loop that runs `len(rest) + 1` times.
///
/// A `str` is measured in **characters**, because that is what Python iterates.
fn walked_display(expr: &Expr) -> Option<(u64, bool)> {
    let counted = |elements: &[Expr], exact: bool| -> Option<(u64, bool)> {
        if elements.iter().any(|it| matches!(it, Expr::Starred(_))) {
            return None;
        }
        Some((u64::try_from(elements.len()).ok()?, exact))
    };
    match expr {
        Expr::List(list) => counted(&list.elts, true),
        Expr::Tuple(tuple) => counted(&tuple.elts, true),
        Expr::Set(set) => counted(&set.elts, false),
        // A `None` key is `**mapping`, which spreads an unknown number of them.
        // A `None` key is `**mapping`, which spreads an unknown number of them.
        Expr::Dict(dict) => {
            if dict.items.iter().any(|item| item.key.is_none()) {
                return None;
            }
            Some((u64::try_from(dict.items.len()).ok()?, false))
        }
        // A `str` is measured in characters, a `bytes` in bytes, because that
        // is what Python iterates. A tuple literal is `Expr::Tuple` above:
        // this parser does not fold one into a constant, so the arm that used
        // to catch `Constant::Tuple` has nothing left to catch.
        Expr::StringLiteral(text) => Some((u64::try_from(text.value.chars().count()).ok()?, true)),
        Expr::BytesLiteral(bytes) => Some((u64::try_from(bytes.value.bytes().count()).ok()?, true)),
        _ => None,
    }
}

/// How many values an iterable yields, where a signature row says so.
///
/// The count is *always* the length of a collection parameter - that is the only
/// length this fragment has a bound variable for - and the relation is what
/// connects the iterable to it. `sorted(records)` and `enumerate(sorted(records))`
/// both answer `records`; `set(records)` answers `records` inexactly.
#[derive(Debug, Clone, PartialEq, Eq)]
struct LengthWalk {
    /// The collection parameter whose length bounds the walk.
    collection: String,
    /// Whether that length is the count itself rather than an upper bound on
    /// it. Conjunctive down the chain: one collapsing callee makes the whole
    /// reading inexact, and an inexact reading is reported as `O` and never as
    /// `Theta`.
    exact: bool,
}

/// The collection parameter this expression iterates, if it is a bare name for
/// one.
fn walked_collection(expr: &Expr, collections: &BTreeSet<String>) -> Option<String> {
    let Expr::Name(name) = expr else {
        return None;
    };
    collections
        .contains(name.id.as_str())
        .then(|| name.id.to_string())
}

fn range_arguments(expr: &Expr) -> Option<&[Expr]> {
    let call = match expr {
        Expr::Call(call) => call,
        _ => return None,
    };
    let named = match call.func.as_ref() {
        Expr::Name(name) => name.id.as_str(),
        _ => return None,
    };
    if named != "range" || !call.arguments.keywords.is_empty() {
        return None;
    }
    match call.arguments.args.len() {
        1..=3 => Some(&call.arguments.args),
        _ => None,
    }
}

/// Whether `expr` is a literal this fragment reads as an integer.
///
/// An integer literal, or a `bool` - `True` is `1` and `False` is `0`,
/// exactly, in Python. A float and a complex are numbers and **not**
/// integers, which is the distinction the previous parser spelled as
/// `Constant::Int` against the rest of one `Constant` enum; here every
/// literal kind is its own node, so the question is about the number's own
/// kind rather than about the literal's.
fn is_integral_literal(expr: &Expr) -> bool {
    match expr {
        Expr::NumberLiteral(number) => matches!(number.value, ast::Number::Int(_)),
        Expr::BooleanLiteral(_) => true,
        _ => false,
    }
}

/// The value of an integer literal, or `None` when `expr` is not one.
///
/// `None` for a literal too large for `i64` as well, which is **not** the same
/// answer as "not an integer": `build_expression` refuses an unrepresentable
/// Python integer as `ArithmeticOverflow` rather than as a non-integer, so it
/// asks about the kind itself rather than going through here.
fn integer_value(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::NumberLiteral(number) => match &number.value {
            ast::Number::Int(value) => value.as_i64(),
            ast::Number::Float(_) | ast::Number::Complex { .. } => None,
        },
        _ => None,
    }
}

/// A `**` exponent that keeps the expression polynomial.
fn literal_exponent(expr: &Expr) -> Option<u32> {
    let exponent = u32::try_from(integer_value(expr)?).ok()?;
    (exponent <= MAX_EXPONENT).then_some(exponent)
}

/// The fragment's operator for a Python one, if it has one.
const fn arith_of(op: &ast::Operator) -> Option<ArithOp> {
    match op {
        ast::Operator::Add => Some(ArithOp::Add),
        ast::Operator::Sub => Some(ArithOp::Sub),
        ast::Operator::Mult => Some(ArithOp::Mul),
        _ => None,
    }
}

/// How deeply nested a conditional expression may be before it is refused.
///
/// Splitting `a if c else b` into a branch is one recursive frame per level,
/// and `a if c else b if d else e` chains to the right without a bracket - so
/// the byte-level guard, which counts brackets and operator characters, does
/// not bound this. Sixty-four is far past anything a human writes and far short
/// of a stack that runs out; past it the ternary is refused, which is the same
/// answer the frontend gave before this ticket and is sound for the same reason.
const MAX_TERNARY_DEPTH: u32 = 64;

/// The largest left-shift this frontend turns into a multiplication.
///
/// `a << k` is `a * 2^k` exactly, and the fragment's literals are `i64`, so the
/// factor has to fit one: `2^62` does and `2^63` does not. Past it the operator
/// is refused rather than saturated - a wrapped factor is a *smaller* number
/// than the truth, which is the one direction a bound may never move.
const MAX_SHIFT: u32 = 62;

/// What can be said about an integer operator the polynomial fragment cannot
/// express.
///
/// Only these two shapes, and the difference between them is the trap in this
/// whole lane. `<<` is the only one of the seven whose result is **larger** than
/// its operand, so handling `Construct::BitwiseOperator` uniformly - bounding
/// `n << 1` by `n` because `n >> 1` is bounded by `n` - under-reports by a
/// factor of two per shift.
#[derive(Debug, Clone, Copy)]
enum Approximated {
    /// `a << k` is exactly `a * 2^k`; the factor is that power of two.
    ///
    /// Exact, so it stays a plain product and the loops counted by it stay
    /// `Theta`.
    Scaled(i64),
    /// The value's magnitude is dominated by the **left** operand's.
    ///
    /// `|a // b| <= |a|`, `|a % b| <= |a|` and `|a >> k| <= |a|` whenever `a` is
    /// non-negative, for every `b != 0` and every `k >= 0`; a divisor of zero or
    /// a negative shift raises before the value is used, and a negative result
    /// makes a `range` over it empty, so an upper bound over `a` holds in every
    /// case.
    ///
    /// # The divisor may not appear
    ///
    /// Division is **anti-monotone** in its second operand while every
    /// `landav_bound::Bound` is weakly monotone, so a bound mentioning the
    /// divisor takes its smallest value exactly where the true quotient takes
    /// its largest: `100 // 1 == 100`, and a bound of `m` reads `1` there. The
    /// inequality above mentions `b` nowhere, which is precisely what makes it
    /// safe to write down.
    ByDividend,
}

/// How `binary` may be approximated, or `None` if it may not be.
///
/// # Both operands must be proven integers first
///
/// Not a formality. It is what lets the *right* operand be left untranslated:
/// an expression this predicate accepts is built from literals, proven-integer
/// names and `+ - * **`, so it contains no call, no attribute and no subscript,
/// and therefore no cost and no effect that dropping it could hide. The left
/// operand is a different matter - it is kept, referenced by the refusal node,
/// and walked - so a region inside it is charged where it stands.
fn approximation_of(
    binary: &ast::ExprBinOp,
    candidates: &BTreeSet<String>,
    collections: &BTreeSet<String>,
) -> Option<Approximated> {
    if !is_integer_expr(&binary.left, candidates, collections)
        || !is_integer_expr(&binary.right, candidates, collections)
    {
        return None;
    }
    match binary.op {
        ast::Operator::FloorDiv | ast::Operator::Mod | ast::Operator::RShift => {
            Some(Approximated::ByDividend)
        }
        ast::Operator::LShift => {
            let shift = literal_shift(&binary.right)?;
            // `1 << 62` is the largest power of two an `i64` holds.
            (shift <= MAX_SHIFT).then(|| Approximated::Scaled(1_i64 << shift))
        }
        _ => None,
    }
}

/// A non-negative literal shift amount.
///
/// A negative one raises `ValueError` in Python and would panic a shift here,
/// so it is not a literal this recognises; a symbolic one makes the result
/// `n * 2^m`, which is not a polynomial and has no `SourceExpr`.
fn literal_shift(expr: &Expr) -> Option<u32> {
    u32::try_from(integer_value(expr)?).ok()
}

/// How the frontend spells an operator it approximates, for the report.
const fn spelling_of(op: &ast::Operator) -> &'static str {
    match op {
        ast::Operator::FloorDiv => "//",
        ast::Operator::Mod => "%",
        ast::Operator::LShift => "<<",
        ast::Operator::RShift => ">>",
        ast::Operator::Div => "/",
        ast::Operator::Pow => "**",
        ast::Operator::BitAnd => "&",
        ast::Operator::BitOr => "|",
        ast::Operator::BitXor => "^",
        ast::Operator::MatMult => "@",
        ast::Operator::Add => "+",
        ast::Operator::Sub => "-",
        ast::Operator::Mult => "*",
    }
}

/// Why a Python operator is not in the fragment.
const fn refusal_for(op: &ast::Operator) -> Construct {
    match op {
        ast::Operator::Div | ast::Operator::FloorDiv | ast::Operator::Mod => {
            Construct::IntegerDivision
        }
        ast::Operator::Pow => Construct::NonPolynomialPower,
        ast::Operator::LShift
        | ast::Operator::RShift
        | ast::Operator::BitOr
        | ast::Operator::BitXor
        | ast::Operator::BitAnd => Construct::BitwiseOperator,
        ast::Operator::MatMult | ast::Operator::Add | ast::Operator::Sub | ast::Operator::Mult => {
            Construct::NonIntegerValue
        }
    }
}

// ---------------------------------------------------------------------------
// the translation
// ---------------------------------------------------------------------------

struct Translator<'a> {
    path: &'a Path,
    index: &'a LineIndex,
    builder: SourceProgramBuilder,
    integers: BTreeSet<String>,
    /// The parameters annotated with a sized builtin collection.
    ///
    /// Parameters only. A local holding a collection has no length the caller
    /// can supply, and one assigned from a region may have any length at all.
    collections: BTreeSet<String>,
    /// Those of [`Self::collections`] annotated with a **concrete** builtin
    /// rather than a protocol. `LAN-134`.
    ///
    /// The receiver set for a resolvable method row, and the reason it is a
    /// second set rather than a flag read off the first: the two questions
    /// have different answers. Trusting a protocol's `__len__` to equal its
    /// iteration count is `LAN-106`'s premise and is published as one; pricing
    /// a protocol's *method* is not a premise but a guess, because the method
    /// is user code that may do anything.
    concrete_collections: BTreeSet<String>,
    /// Lengths this translation read, whichever builder the node landed in.
    /// Kept on the translator rather than the builder because a value read
    /// inside a discarded expression is read by the *function*, and its node
    /// goes to a scratch program that is thrown away. See
    /// [`landav_its::SourceProgram::reads_length`].
    lengths_read: BTreeSet<VarName>,
    /// Every name the module and this function bind, or `None` when this pass
    /// could not enumerate them.
    ///
    /// A callee found here is not the builtin the signature pack is describing.
    /// `None` disqualifies every signature: see [`bindings_of`], and
    /// [`landav_fdk::SignaturePack`] for the residual case neither covers.
    shadowed: Option<BTreeSet<String>>,
    /// Every name this function's body binds, parameters excluded. A
    /// parameter absent from here holds what the caller passed at every point
    /// in the body, which is what a method row's receiver rule needs.
    /// `None` refuses every receiver: see [`bindings_of`].
    rebound: Option<BTreeSet<String>>,
    /// The signatures a call may be resolved against.
    pack: &'a SignaturePack,
    /// The class this function is a method of, if any. `LAN-113`.
    class: Option<&'a str>,
    /// The name a sibling call is spelled on - the method's first parameter -
    /// or `None` for a module-level function. `LAN-113`.
    receiver: Option<String>,
    /// Whether [`Self::receiver`] is an instance of [`Self::class`], rather
    /// than the class itself or an ordinary first argument. `LAN-120`.
    instance_method: bool,
    /// Fields of `self` this translation priced a method call on. `LAN-127`.
    ///
    /// Collected here rather than read back off the program by the driver
    /// because the node cannot carry it: a call's `detail` is the method
    /// spelling (`LAN-108`), there is one of them, and widening it to
    /// `.field.method` would rename the detail of every field-receiver call
    /// that stays a hole and so move the refusal tallies. The premise needs
    /// the field, so the field travels separately.
    collection_fields: BTreeSet<String>,
    /// What the module says about a store on the receiver. `LAN-120`.
    stores: &'a StoreFacts,
    /// What the module's once-bound import names stand for. `LAN-128`.
    imports: &'a BTreeMap<String, String>,
    /// The module's once-bound function names. `LAN-129`.
    module_functions: &'a BTreeSet<String>,
    /// This function's own parameter names: a parameter named like a module
    /// function is the parameter, not the function.
    parameters: &'a [String],
    /// The constant-cost sibling methods a `self.m()` may be declared against.
    /// `LAN-113`; see [`Siblings`].
    siblings: Option<&'a Siblings>,
    /// Bounds composed at sibling call sites, in the order their indices were
    /// handed out. `LAN-116`.
    ///
    /// Kept on the translator and not the builder, for the reason
    /// [`Translator::lengths_read`] is: a `self.m()` evaluated for its effect
    /// is translated into a scratch builder that is thrown away, and only the
    /// declared effect - which carries the *index* - is copied across onto the
    /// real statement node. A bound pushed into the scratch builder's table
    /// would leave that index dangling, and the engine would charge a hole.
    /// Moved into the real builder once, after the body is translated.
    composed: Vec<Composed>,
    /// How many collection walks have been lowered, to keep their synthetic
    /// counters apart.
    walks: u32,
    /// Whether the expression being translated is evaluated for its **effect**
    /// and its value thrown away.
    ///
    /// True exactly while [`Translator::hoisted`] is running, and `hoisted`
    /// translates into a scratch builder that is discarded whole - only the
    /// refusals it found survive, and they survive through
    /// [`landav_its::SourceProgram::unsupported_nodes`], which *scans* the arena
    /// rather than walking it. Two things follow, and the collection lane rests
    /// on both:
    ///
    /// * a node built here never reaches the program, so a form whose value the
    ///   fragment cannot hold may return any placeholder at all rather than a
    ///   refusal - `x = [1, 2, 3]` refuses because `x` holds a list, not because
    ///   building the list was unanalysable, and an expression costs no source
    ///   step of its own;
    /// * an orphan is harmless here, because the scan finds it - so the
    ///   *elements* of such a form can be translated for their own refusals
    ///   without the parent having to reference them.
    ///
    /// Neither holds in a value position, which is why this is a flag and not a
    /// blanket change: `if [1, 2]:` is a truth test whose answer decides a
    /// branch, and `landav_its::lower` builds a guard out of it.
    discarding: bool,
    /// Whether the expression's value is read by **nothing at all**.
    ///
    /// Strictly narrower than [`Translator::discarding`], and the two are not
    /// the same question. `discarding` says the nodes go to a scratch builder,
    /// which is true of the right-hand side of `x = a and b` as well - that
    /// value is hoisted for its refusals only.
    ///
    /// This flag is for the positions where there is no value slot at all: a
    /// `return`, whose [`landav_its::SourceStmt::Return`] never represents what
    /// is returned; a bare expression statement; and, since `LAN-117`, a
    /// binding to a name this fragment cannot hold, where the value goes to a
    /// name nothing will read as a number. There the only question a boolean,
    /// a comparison or a ternary raises is what it **costs**, and the answer is
    /// its operands' regions and nothing else. `return a and b` can no more
    /// publish a bound variable than `return [a]` can, because there is
    /// nowhere for the value to go.
    ///
    /// Before `LAN-117` a binding kept its refusal so that the report could say
    /// *why* `x` was no longer an integer. The binding is not reported at all
    /// now - it is bounded work, not a hole - and the reason surfaces where it
    /// matters: at the `range(x)` or the guard that reads `x`, which refuses
    /// as `non-integer-value: x` exactly as before.
    /// `a_conjunction_bound_to_a_name_is_bounded_work` pins the flip.
    value_discarded: bool,
    /// Whether the expression being translated is the subject of a **truth
    /// test** rather than a value the fragment will read as a number.
    ///
    /// The third member of the family above, and the narrowest. `if f(x):`
    /// spells as `f(x) != 0` here because truthiness is a Python fact this
    /// crate owns, and the comparison is what the fragment holds - but nothing
    /// reads the *number*: the guard it produces is `either branch`, which is
    /// what `landav_its::lower` already emits for a condition it cannot
    /// translate.
    ///
    /// That is exactly the position where a signature may be resolved outside a
    /// scratch builder. `x = isinstance(a, b)` may not: the binding names a
    /// value, and this fragment has none for a `bool`. See
    /// [`Translator::declaration_for`].
    truth_test: bool,
}

impl Translator<'_> {
    fn origin<T: Ranged>(&self, node: &T) -> Origin {
        origin_of(self.path, self.index, node)
    }

    /// The position just past a node. See [`origin_past`].
    fn origin_after<T: Ranged>(&self, node: &T) -> Origin {
        origin_past(self.path, self.index, node)
    }

    // -- statements ---------------------------------------------------------

    /// Translates a block.
    ///
    /// Recursive, which is safe: block nesting is capped at
    /// `MAX_NESTING_DEPTH` by the byte-level guard before the parser runs.
    fn block(&mut self, body: &[Stmt]) -> Vec<StmtId> {
        body.iter().flat_map(|stmt| self.statement(stmt)).collect()
    }

    fn statement(&mut self, statement: &Stmt) -> Vec<StmtId> {
        match statement {
            Stmt::Assign(assign) => self.assign(assign),
            Stmt::AugAssign(assign) => self.aug_assign(assign),
            Stmt::AnnAssign(assign) => self.ann_assign(assign),
            Stmt::If(branch) => {
                let cond = self.condition(&branch.test);
                let then_body = self.block(&branch.body);
                let else_body = self.else_block(&branch.elif_else_clauses);
                let origin = self.origin(branch);
                vec![self.builder.if_else(cond, then_body, else_body, origin)]
            }
            Stmt::While(loop_stmt) => {
                if !loop_stmt.orelse.is_empty() {
                    return vec![self.refuse_stmt_detailed(
                        Construct::ExceptionalControlFlow,
                        "while ... else",
                        loop_stmt,
                    )];
                }
                let cond = self.condition(&loop_stmt.test);
                let body = self.block(&loop_stmt.body);
                let origin = self.origin(loop_stmt);
                vec![self.builder.while_loop(cond, body, origin)]
            }
            // `async for` first, and the order is load-bearing. This parser
            // carries it as `is_async` on the ordinary `For` node rather than
            // as a variant of its own, so the counted-loop arm below would
            // otherwise take it - and an `async for` iterates an `__anext__`
            // that is user code, which a trip count must not be derived over.
            // The compiler says so: with the arms the other way round this one
            // is an unreachable pattern, which is the warning that caught it.
            Stmt::For(loop_stmt) if loop_stmt.is_async => {
                vec![self.refuse_stmt(Construct::Coroutine, loop_stmt)]
            }
            Stmt::For(loop_stmt) => self.for_loop(loop_stmt),
            Stmt::Return(ret) => {
                // The returned value contributes nothing to runtime, but it may
                // *contain* something that has to be refused. It is translated
                // for that reason alone, and the refusals are hoisted to
                // statements **here**, at the position the expression is
                // evaluated - see `refusals_of`. Dropping the handle instead
                // left the refusal in the arena with nothing pointing at it,
                // which `landav_its::lower` still reported but which a consumer
                // walking the control structure could not place.
                let mut statements = match &ret.value {
                    Some(value) => self.discarded_cost_of(value),
                    None => Vec::new(),
                };
                let origin = self.origin(ret);
                statements.push(self.builder.return_stmt(origin));
                statements
            }
            Stmt::Pass(_) => Vec::new(),
            Stmt::Expr(bare) => self.bare_expression(bare),

            Stmt::Break(node) => vec![self.refuse_stmt(Construct::LoopJump, node)],
            Stmt::Continue(node) => vec![self.refuse_stmt(Construct::LoopJump, node)],
            Stmt::Raise(node) => self.raise(node),
            // `except*` runs **several** handlers for one exception group, so
            // the sum over its clauses is still the honest upper bound and the
            // shape is the same. It stays refused all the same: it is rare
            // enough that the corpus does not pay for it, and every construct
            // accepted here is soundness surface.
            //
            // The guard is load-bearing. This parser carries `except*` as
            // `is_star` on the ordinary `Try` node rather than as a variant of
            // its own, so an arm matching `Stmt::Try` without asking would
            // hand an `except*` to `try_statement` and derive a bound for
            // control flow nobody modelled. Same for the three `is_async`
            // guards here and above: an `async with` runs `__aenter__`, an
            // `async def` is a coroutine, and each must refuse rather than be
            // handled as its synchronous spelling. Guards come first,
            // deliberately.
            Stmt::Try(node) if node.is_star => {
                vec![self.refuse_stmt(Construct::ExceptionalControlFlow, node)]
            }
            Stmt::Try(node) => self.try_statement(node),
            Stmt::Assert(node) => vec![self.refuse_stmt(Construct::ExceptionalControlFlow, node)],
            Stmt::With(node) if node.is_async => {
                vec![self.refuse_stmt(Construct::Coroutine, node)]
            }
            Stmt::With(node) => self.with_statement(node),
            Stmt::FunctionDef(node) if node.is_async => {
                vec![self.refuse_stmt(Construct::Coroutine, node)]
            }
            Stmt::FunctionDef(node) => vec![self.refuse_stmt(Construct::Declaration, node)],
            Stmt::ClassDef(node) => vec![self.refuse_stmt(Construct::Declaration, node)],
            Stmt::Import(node) => vec![self.refuse_stmt(Construct::Declaration, node)],
            Stmt::ImportFrom(node) => vec![self.refuse_stmt(Construct::Declaration, node)],
            // `!ls` and `%timeit` in a notebook cell. A `.py` file parsed as
            // a module never produces one, so this arm is unreachable in this
            // frontend today - and it is written out rather than left to a
            // catch-all because this file has no catch-all by design: a node
            // nobody thought about must refuse loudly, not vanish. A shell
            // escape is a call to something this analysis cannot see, which is
            // exactly what `Call` already says.
            Stmt::IpyEscapeCommand(node) => vec![self.refuse_stmt(Construct::Call, node)],
            Stmt::Global(node) => vec![self.refuse_stmt(Construct::BindingForm, node)],
            Stmt::Nonlocal(node) => vec![self.refuse_stmt(Construct::BindingForm, node)],
            Stmt::Delete(node) => vec![self.refuse_stmt(Construct::BindingForm, node)],
            Stmt::Match(node) => vec![self.refuse_stmt(Construct::PatternMatch, node)],
            Stmt::TypeAlias(node) => vec![self.refuse_stmt(Construct::Declaration, node)],
        }
    }

    /// `raise`, and the expression beside it.
    ///
    /// # One charged step, and an edge out of the region it stands in
    ///
    /// A `raise` used to be one whole-statement refusal, which was sound - the
    /// hole denotes `omega` - and cost the code around it everything: a region
    /// forgets every value the analysis knew, so a `raise` at the end of a
    /// `try` body erased the trip count of a loop in the handler beside it.
    ///
    /// It assigns to nothing and costs one step, so it is now spelled as
    /// [`landav_its::SourceStmt::Raise`]. **The step alone would be unsound**:
    /// `for i in range(n): raise ValueError` executes two steps for every `n`,
    /// and an engine charging the step without also learning that the loop can
    /// be left early reports `Theta(2n)` - complete, exact, no holes. The edge
    /// is the other half of this change and lives in `landav-engine`'s
    /// `exits_within`.
    ///
    /// # The expression is still translated
    ///
    /// `raise ValueError(compute(n))` runs a call, and a call has an unknown
    /// cost. Accepting the statement without translating what is inside it
    /// would leave that call in no arena at all - invisible to the refusal scan
    /// as well as to the walk - and the function would publish a bound that
    /// omits it. A bare class name is the exception: a global lookup runs no
    /// user code and binds nothing, so there is nothing to charge and nothing
    /// to refuse.
    fn raise(&mut self, node: &ast::StmtRaise) -> Vec<StmtId> {
        let mut statements = Vec::new();
        for expression in [node.exc.as_deref(), node.cause.as_deref()]
            .into_iter()
            .flatten()
        {
            // Translated with the value discarded (`LAN-118`): what is raised
            // goes to no name this fragment reads, so `raise exc` with a local
            // `exc` is the step and `raise ValueError(explain(n))` is the step
            // plus the call, named where it stands.
            if !is_name_lookup(expression) {
                statements.extend(self.discarded_cost_of(expression));
            }
        }
        let origin = self.origin(node);
        statements.push(self.builder.raise_stmt(origin));
        statements
    }

    /// `try` / `except` / `else` / `finally`.
    ///
    /// Becomes one [`landav_its::SourceStmt::Protected`], whose cost rule -
    /// `body + handler + cleanup`, never exact - is stated there. What is
    /// decided *here* is which Python clause goes into which slot:
    ///
    /// * the `else` clause joins the **body**. It runs after the body exactly
    ///   when the body completed, so it is on the body's path and on no other;
    /// * every `except` clause joins the **handler**, concatenated. Exactly one
    ///   of them runs, so their sum dominates whichever it is;
    /// * `finally` is the **cleanup**, and the whole point of the slot is that
    ///   it sits outside the choice: charging it to the exceptional path only
    ///   understates every normal run by the entire `finally` body.
    ///
    /// # `except E as e` is a rebinding, and it is checked
    ///
    /// The engine forgets every readable name on the way *out* of a
    /// `Protected`, which covers a later trip count. It cannot cover one inside
    /// the handler itself: `except ValueError as n:` followed by
    /// `for i in range(n):` would read `n` as the caller's integer when it now
    /// holds an exception object. There is no expression for what it holds, so
    /// the clause opens with a refusal that forgets it - and only when the name
    /// is one this pass tracks, so the overwhelmingly common
    /// `except ValueError as e:` costs nothing.
    ///
    /// A collection parameter counts as tracked for the same reason: the bound
    /// its length contributes is a fact about the object that name denotes, and
    /// rebinding the name is not a change the length variable survives.
    fn try_statement(&mut self, node: &ast::StmtTry) -> Vec<StmtId> {
        let mut body = self.block(&node.body);
        body.extend(self.block(&node.orelse));

        let mut handler = Vec::new();
        for clause in &node.handlers {
            let ast::ExceptHandler::ExceptHandler(clause) = clause;
            // `except E:` evaluates `E` to decide whether the clause matches,
            // and `except self.errors:` runs a `property` getter to do it.
            if let Some(kind) = &clause.type_
                && !is_name_lookup(kind)
            {
                handler.extend(self.refusals_of(kind));
            }
            if let Some(name) = &clause.name
                && (self.integers.contains(name.as_str())
                    || self.collections.contains(name.as_str()))
            {
                handler.push(self.refuse_named_binding(
                    Construct::BindingForm,
                    name.as_str(),
                    clause,
                ));
            }
            handler.extend(self.block(&clause.body));
        }

        let cleanup = self.block(&node.finalbody);
        let origin = self.origin(node);
        vec![self.builder.protected(body, handler, cleanup, origin)]
    }

    /// `with`, which is a body between two calls the source text does not show.
    ///
    /// # No new theory, and two calls the frontend could not previously see
    ///
    /// `with lock:` evaluates `lock`, calls `lock.__enter__()`, runs the body,
    /// and calls `lock.__exit__(...)` - on the normal path *and* on the
    /// exceptional one, which is the entire reason the statement exists. Both
    /// are calls to arbitrary user code, and this frontend already refuses
    /// every call it can see as [`Construct::Call`]. These two are no different
    /// for being implicit, and naming them anything else tells a user their
    /// exception handling was refused when what they need to know is that a
    /// context manager's `__exit__` has no bound.
    ///
    /// `__exit__` goes in the cleanup slot for the same reason `finally` does.
    ///
    /// # What the `__enter__` hole costs the body, and why that is right
    ///
    /// A call is a region, and a region forgets every readable name, so a
    /// counted loop *inside* a `with` loses the endpoint it is counted by. That
    /// is a real loss and it is not one to reach around: the value bound by
    /// `with ... as name` comes from `__enter__`, so a `with cm as n:` over an
    /// integer parameter `n` is exactly the case where reading it afterwards
    /// would be wrong. Every `__enter__` precedes the body, so this is enforced
    /// without a special case for the target.
    ///
    /// The gain is the body being *translated at all*. It used to be one opaque
    /// statement refusal that swallowed everything inside it; now a call in a
    /// `with` body is a named hole at its own position, charged once per
    /// iteration of the loop that runs it.
    fn with_statement(&mut self, node: &ast::StmtWith) -> Vec<StmtId> {
        let origin = self.origin(node);
        // `__exit__` runs after the last statement of the block, and reporting
        // it there is also what keeps it distinguishable from `__enter__`: a
        // consumer joining a hole to the refusal carrying its specifics has only
        // position and construct to join on.
        let closing = self.origin_after(node);
        let mut body = Vec::new();
        let mut cleanup = Vec::new();
        for (position, item) in node.items.iter().enumerate() {
            if !is_name_lookup(&item.context_expr) {
                body.extend(self.refusals_of(&item.context_expr));
            }
            // The `with` line executes, so exactly one node has to carry its
            // step - a statement executes once however many context managers it
            // opens, and `refusals_of` above emits only fragments. The first
            // `__enter__` is that node.
            let extent = if position == 0 {
                Extent::Statement
            } else {
                Extent::Fragment
            };
            // Spelled as methods, because they are: the protocol calls a
            // `with` makes on its context manager, never a bare name a row
            // could stand for. See the call arm for the convention.
            body.push(self.builder.unsupported_stmt_with(
                Construct::Call,
                Some(Symbol::from(".__enter__")),
                extent,
                origin.clone(),
            ));
            cleanup.push(self.builder.unsupported_stmt_with(
                Construct::Call,
                Some(Symbol::from(".__exit__")),
                Extent::Fragment,
                closing.clone(),
            ));
        }
        body.extend(self.block(&node.body));
        vec![self.builder.protected(body, Vec::new(), cleanup, origin)]
    }

    fn assign(&mut self, assign: &ast::StmtAssign) -> Vec<StmtId> {
        // `LAN-118`: a value stored through a target this fragment cannot bind
        // is read by nothing here - the store is the region, and the store's
        // `Writes` say what it reaches - so the value is translated for its
        // cost alone, as a `return`'s is. `self.items = items` is one hole,
        // named for the store, and not a second one for reading `items`.
        let [target] = assign.targets.as_slice() else {
            // `a = b = 0` binds two names; the fragment's assignment binds one.
            let mut statements = self.discarded_cost_of(&assign.value);
            statements.push(self.refuse_targets(assign, assign.targets.iter()));
            return statements;
        };
        let Expr::Name(name) = target else {
            let mut statements = self.discarded_cost_of(&assign.value);
            let store = self
                .plain_store(assign, target)
                .unwrap_or_else(|| self.refuse_targets(assign, [target]));
            statements.push(store);
            return statements;
        };
        self.bind_expression(name.id.as_str(), target, &assign.value, assign, 0)
    }

    /// `self.attr = v` as bounded work, when the module says nothing
    /// intercepts it; `None` otherwise, and the caller refuses. `LAN-120`.
    ///
    /// # What is being claimed
    ///
    /// That the store is `object.__setattr__`: one step, no local rebound,
    /// an object mutated. The receiver has to be the method's first parameter
    /// in an instance method, not rebound before this line (a `self = other`
    /// makes it some other object), and the enclosing class's chain - see
    /// [`StoreFacts`] - has to define no `__setattr__`, no `__slots__`, no
    /// metaclass or class decorator, and no class-level binding of `attr`.
    /// What the chain cannot see is published as the `plain-attribute-store`
    /// premise, read back off this node's `detail` by the driver.
    ///
    /// `mutates_arguments` is `false` (`LAN-122`): what the premise says is
    /// precisely that this is `object.__setattr__`, which writes the
    /// instance's own dictionary or slot and touches no other object, so a
    /// parameter's length (`LAN-101`'s volatile names) is the same after this
    /// line as before it. `LAN-120` shipped it as `true` to stay neutral on
    /// lengths; that was a second claim stacked on the same premise for
    /// nothing the premise did not already cover. `rebinds_locals` is
    /// `false`: no name in this frame changes. A store the chain refuses keeps
    /// the refusal's `mutates`, because there a `__setattr__` may run anything.
    ///
    /// An augmented store (`self.n += 1`) is deliberately not this: it reads
    /// `self.n`, which may run a `property`, and the operator may be user code
    /// on whatever is stored.
    fn plain_store<T: Ranged>(&mut self, node: &T, target: &Expr) -> Option<StmtId> {
        if !self.instance_method {
            return None;
        }
        let class = self.class?;
        let receiver = self.receiver.as_deref()?;
        let Expr::Attribute(attribute) = target else {
            return None;
        };
        let Expr::Name(value) = attribute.value.as_ref() else {
            return None;
        };
        if value.id.as_str() != receiver {
            return None;
        }
        if self
            .rebound
            .as_ref()
            .is_none_or(|names| names.contains(receiver))
        {
            return None;
        }
        if !self.stores.plain(class, attribute.attr.as_str()) {
            return None;
        }
        let origin = self.origin(node);
        Some(self.builder.declared_stmt_writing(
            Construct::ComplexAssignmentTarget,
            Some(Symbol::from(format!(".{}", attribute.attr))),
            Extent::Statement,
            DeclaredEffect::new(0, false, false),
            Writes::nothing(),
            origin,
        ))
    }

    /// Emits `name = value`, splitting a conditional expression into a branch.
    ///
    /// # Why a ternary is a statement here and not an expression
    ///
    /// `x = a if c else b` and the four-line `if` that spells it out are the
    /// same program, and the engine has derived the second since it existed.
    /// What separated them was the shape of this frontend: an expression
    /// translation that could only return an `ExprId` had nowhere to put a
    /// branch, so the ternary became one opaque region - the sole blocker for
    /// 118 stdlib functions across 369 sites.
    ///
    /// Rewriting it into [`landav_its::SourceStmt::If`] reaches the arithmetic
    /// that already exists: the test is charged once whichever way it goes, and
    /// the arms are combined by **maximum** by `TripCount::branching`, because
    /// exactly one of them runs.
    ///
    /// # Why not hoist the arms' refusals instead
    ///
    /// That is the cheaper change and it is permanently loose.
    /// [`Translator::refusals_of`] turns the refusals inside an expression into
    /// a *list* of statements, and the engine **sums** a statement list - right
    /// for `x = f(n) + g(n)`, where both calls happen, and wrong here, where one
    /// does. Arms costing 10 and 3 would be reported at 13 where the truth is
    /// 10: sound, and wrong on every one of those 369 sites for ever.
    ///
    /// # What this does not buy
    ///
    /// The ternary's *value*. `x` afterwards holds one of two numbers and the
    /// fragment has no expression for that - there is no maximum in
    /// [`landav_its::SourceExpr`] and deliberately never will be, since every
    /// variant of it must denote a polynomial. The name is bound inside each
    /// arm, so a later trip count over `x` reads it as a value no arm can vouch
    /// for and holes, which is the honest answer.
    fn bind_expression<T: Ranged>(
        &mut self,
        name: &str,
        target: &Expr,
        value: &Expr,
        node: &T,
        depth: u32,
    ) -> Vec<StmtId> {
        if let Expr::If(ternary) = value
            && depth < MAX_TERNARY_DEPTH
        {
            let cond = self.condition(&ternary.test);
            let then_body = self.bind_expression(name, target, &ternary.body, node, depth + 1);
            let else_body = self.bind_expression(name, target, &ternary.orelse, node, depth + 1);
            let origin = self.origin(ternary);
            return vec![self.builder.if_else(cond, then_body, else_body, origin)];
        }
        if !self.integers.contains(name) {
            return self.declare_binding(name, target, value);
        }
        let translated = self.expression(value);
        self.bind(name, translated, node)
    }

    /// Binds a name this fragment cannot hold a value for: the value's own
    /// cost, one step, and the name forgotten. `LAN-117`.
    ///
    /// # Why this is not a refusal
    ///
    /// [`Translator::refuse_binding`] reported `x = v` as a hole because the
    /// value of `x` afterwards is one the fragment cannot write down. That is
    /// true and it is not a cost: binding a name is one step whatever is bound,
    /// and what the value costs to *compute* is hoisted in front of it, exactly
    /// as before. The hole stood in for an unknown value, and the engine has a
    /// narrower answer for that - `Writes::only` forgets `x` (and `len(x)`,
    /// when `x` is a collection) and nothing else, which is what `LAN-100`
    /// established for the refused form. A later read of `x` that needs its
    /// value refuses on its own, at the guard or the `range` that reads it.
    ///
    /// The value is translated with its value discarded, not merely hoisted:
    /// `x = a and b` costs `a` and `b`, and the `conditional-expression` region
    /// that stood for the value is gone with the value. A call, an attribute,
    /// an operator over operands this fragment cannot type - anything whose
    /// cost is unknown - still refuses inside the value, so `x = a + b` over two
    /// strings keeps its hole where the `__add__` is.
    ///
    /// An augmented assignment is **not** this: `s += v` runs `__iadd__`, which
    /// is user code, and stays with [`Translator::refuse_binding`].
    fn declare_binding(&mut self, name: &str, target: &Expr, value: &Expr) -> Vec<StmtId> {
        let mut statements = self.discarded_cost_of(value);
        let origin = self.origin(target);
        statements.push(self.builder.declared_stmt_writing(
            Construct::NonIntegerValue,
            Some(Symbol::from(name)),
            Extent::Statement,
            DeclaredEffect::new(0, true, false),
            Writes::only(self.rebound_names(name)),
            origin,
        ));
        statements
    }

    /// The `else` arm of an `if`, rebuilt from this parser's flat clause list.
    ///
    /// `if a: X elif b: Y else: Z` arrives as **one** `If` carrying two
    /// clauses, where the previous parser nested a whole second `If` inside
    /// the first one's `orelse`. [`landav_its::SourceStmt::If`] still takes
    /// one test, one then-body and one else-body, so folding the clauses from
    /// the right rebuilds exactly that nesting and an `elif` costs what it
    /// always did: the engine maximises over two arms at a time, down the
    /// chain.
    ///
    /// Concatenating the clauses instead would be the quiet bug - the engine
    /// **sums** a statement list, so a three-way chain would be charged all
    /// three branches where exactly one runs.
    fn else_block(&mut self, clauses: &[ast::ElifElseClause]) -> Vec<StmtId> {
        let Some((clause, rest)) = clauses.split_first() else {
            return Vec::new();
        };
        // A clause with no test is the `else`, and it is always last.
        let Some(test) = clause.test.as_ref() else {
            return self.block(&clause.body);
        };
        let cond = self.condition(test);
        let then_body = self.block(&clause.body);
        let else_body = self.else_block(rest);
        let origin = self.origin(clause);
        vec![self.builder.if_else(cond, then_body, else_body, origin)]
    }

    fn aug_assign(&mut self, assign: &ast::StmtAugAssign) -> Vec<StmtId> {
        let Expr::Name(name) = assign.target.as_ref() else {
            // The store runs `__iadd__` on whatever the target holds and is the
            // region; the value is read by nothing here (`LAN-118`).
            let mut statements = self.discarded_cost_of(&assign.value);
            statements.push(self.refuse_targets(assign, [assign.target.as_ref()]));
            return statements;
        };
        let Some(op) = arith_of(&assign.op) else {
            // `x //= e` rebinds `x`, and the operator may run user code on
            // whatever `x` holds. The value is not translated here, so its
            // interior speaks for the statement.
            let mut writes = self.target_writes([assign.target.as_ref()]);
            if rebinds_the_frame([assign.value.as_ref()]) {
                writes = Writes::frame();
            } else if let Locals::AtMost(names) = writes.locals() {
                writes = Writes::at_most(names.iter().cloned());
            }
            let origin = self.origin(assign);
            return vec![self.builder.unsupported_stmt_writing(
                refusal_for(&assign.op),
                None,
                Extent::Statement,
                writes,
                origin,
            )];
        };
        if !self.integers.contains(name.id.as_str()) {
            // `x += e` reads `x` as well as writing it, and both are refusals
            // about the same name at the same position - the read cannot be
            // turned into a value, and neither can what the statement leaves
            // behind. They were charged separately, and the value was
            // translated twice on top of that: `m += obj.k` produced
            // `attribute` twice at one column and `non-integer-value` twice at
            // another, five regions for a two-line function. One construct at
            // one position is one region: the report names one fix once, the
            // per-construct ledger counts one occurrence once, and filling the
            // hole adds the read's cost once.
            return self.refuse_binding(name.id.as_str(), assign.target.as_ref(), &assign.value);
        }
        // `x += e` is `x = x + e`. The expansion is a Python fact, and it
        // stays on this side of the boundary.
        let origin = self.origin(assign);
        let read = self.read(name.id.as_str(), assign.target.as_ref());
        let value = self.expression(&assign.value);
        let combined = self.builder.arith(op, read, value, origin);
        self.bind(name.id.as_str(), combined, assign)
    }

    fn ann_assign(&mut self, assign: &ast::StmtAnnAssign) -> Vec<StmtId> {
        let Some(value) = &assign.value else {
            // `x: int` with no value binds nothing.
            return Vec::new();
        };
        let Expr::Name(name) = assign.target.as_ref() else {
            let mut statements = self.discarded_cost_of(value);
            let store = self
                .plain_store(assign, assign.target.as_ref())
                .unwrap_or_else(|| self.refuse_targets(assign, [assign.target.as_ref()]));
            statements.push(store);
            return statements;
        };
        // `x: str = v` binds a name this fragment cannot hold, exactly as an
        // unannotated `x = v` to a non-integer does; `LAN-118` gives it the
        // same answer (`LAN-117`'s `declare_binding`): the value's cost, one
        // step, and the name forgotten.
        if !annotation_is_int(Some(&assign.annotation)) {
            return self.declare_binding(name.id.as_str(), assign.target.as_ref(), value);
        }
        self.bind_expression(name.id.as_str(), assign.target.as_ref(), value, assign, 0)
    }

    /// Emits `name = value`.
    ///
    /// The caller has already established that `name` is a proven integer;
    /// [`Translator::declare_binding`] is the path for when it has not.
    fn bind<T: Ranged>(&mut self, name: &str, value: ExprId, node: &T) -> Vec<StmtId> {
        let origin = self.origin(node);
        vec![self.builder.assign(VarName::new(name), value, origin)]
    }

    /// Refuses an augmented assignment whose target is not a proven integer,
    /// keeping the value's own refusals as statements in front of it.
    ///
    /// Since `LAN-117` a plain binding is [`Translator::declare_binding`]; this
    /// is what remains. `s += v` reads `s`, runs `__iadd__` on it - user code
    /// with a cost this fragment cannot see - and rebinds it, so the statement
    /// is a hole and not bounded work. A call on the right-hand side is a
    /// second refusal, and both are real. Hoisting the second means the arena
    /// holds no node that the statement tree cannot reach - see
    /// [`Translator::refusals_of`].
    fn refuse_binding(&mut self, name: &str, target: &Expr, value: &Expr) -> Vec<StmtId> {
        let mut statements = self.refusals_of(value);
        statements.push(self.refuse_named_binding(Construct::NonIntegerValue, name, target));
        statements
    }

    /// Refuses a statement that binds exactly `name`, saying so.
    ///
    /// `LAN-100`. The statement stays refused - its value is one this fragment
    /// cannot hold - but what it *does* is known: it rebinds one local and
    /// touches no object, so every other value the engine knew survives it. A
    /// collection parameter's length is a name the source cannot spell, and it
    /// is rebound with the parameter, so it is listed beside it.
    fn refuse_named_binding<T: Ranged>(
        &mut self,
        construct: Construct,
        name: &str,
        node: &T,
    ) -> StmtId {
        let origin = self.origin(node);
        self.builder.unsupported_stmt_writing(
            construct,
            Some(Symbol::from(name)),
            Extent::Statement,
            Writes::only(self.rebound_names(name)),
            origin,
        )
    }

    /// Refuses an assignment whose targets this fragment cannot bind, saying
    /// which locals they reach.
    ///
    /// `LAN-100`. `a = b = 0` rebinds two known names and nothing else; `x.y =
    /// v` rebinds no local and runs a setter; `a, b = pair` rebinds two names
    /// and runs an `__iter__`. Each is narrower than "anything", which is what
    /// the construct answers for all three, and each is what the engine needs
    /// to keep a trip count read three lines earlier. The value's own refusals
    /// are hoisted separately by the caller and carry their own answer.
    fn refuse_targets<'e, T: Ranged>(
        &mut self,
        node: &T,
        targets: impl IntoIterator<Item = &'e Expr>,
    ) -> StmtId {
        let writes = self.target_writes(targets);
        let origin = self.origin(node);
        self.builder.unsupported_stmt_writing(
            Construct::ComplexAssignmentTarget,
            None,
            Extent::Statement,
            writes,
            origin,
        )
    }

    /// The variables a binding of `name` rebinds: the name, and the length
    /// variable standing beside it if `name` is a collection parameter.
    fn rebound_names(&self, name: &str) -> Vec<VarName> {
        let mut names = vec![VarName::new(name)];
        if self.collections.contains(name) {
            names.push(length_var(name));
        }
        names
    }

    /// What binding `targets` may change. See [`Translator::refuse_targets`].
    fn target_writes<'e>(&self, targets: impl IntoIterator<Item = &'e Expr>) -> Writes {
        let mut names: Vec<VarName> = Vec::new();
        let mut mutates = false;
        let mut work: Vec<&Expr> = targets.into_iter().collect();
        while let Some(target) = work.pop() {
            match target {
                Expr::Name(name) => names.extend(self.rebound_names(name.id.as_str())),
                // Unpacking runs an `__iter__` on the value, which is user code.
                Expr::Tuple(tuple) => {
                    mutates = true;
                    work.extend(tuple.elts.iter());
                }
                Expr::List(list) => {
                    mutates = true;
                    work.extend(list.elts.iter());
                }
                Expr::Starred(starred) => {
                    mutates = true;
                    work.push(starred.value.as_ref());
                }
                // A setter and a `__setitem__` run in their own frame and
                // rebind nothing here - unless the object or the index hides a
                // walrus or a call, which the fragment did not translate.
                Expr::Attribute(attribute) => {
                    mutates = true;
                    if rebinds_the_frame([attribute.value.as_ref()]) {
                        return Writes::frame();
                    }
                }
                Expr::Subscript(subscript) => {
                    mutates = true;
                    if rebinds_the_frame([subscript.value.as_ref(), subscript.slice.as_ref()]) {
                        return Writes::frame();
                    }
                }
                // Not a target Python accepts; refuse as widely as possible
                // rather than guess.
                _ => return Writes::frame(),
            }
        }
        if mutates {
            Writes::at_most(names)
        } else {
            Writes::only(names)
        }
    }

    /// Refuses an expression, saying what its untranslated interior may
    /// change. See [`effect_of_untranslated`].
    fn refuse_expr(
        &mut self,
        construct: Construct,
        detail: Option<&str>,
        node: &Expr,
        origin: Origin,
    ) -> ExprId {
        let writes = effect_of_untranslated([node]);
        self.builder
            .unsupported_expr_writing(construct, detail.map(Symbol::from), writes, origin)
    }

    /// The condition counterpart of [`Translator::refuse_expr`], over every
    /// operand the refused condition would have evaluated.
    fn refuse_cond<'e>(
        &mut self,
        construct: Construct,
        detail: Option<&str>,
        roots: impl IntoIterator<Item = &'e Expr>,
        origin: Origin,
    ) -> CondId {
        let writes = effect_of_untranslated(roots);
        self.builder
            .unsupported_cond_writing(construct, detail.map(Symbol::from), writes, origin)
    }

    /// `for x in items:` where `items` is a collection parameter.
    ///
    /// # Why the counter is synthetic rather than the loop's own target
    ///
    /// The target binds an **element**, and an element of a `list` may be a
    /// string. [`landav_its::VarName`] promises a mathematical integer, so the
    /// target may not become one - `integer_names` already dooms it, which is
    /// what makes a read of it in the body refuse.
    ///
    /// But [`landav_its::SourceStmt::ForRange`] needs *some* counter, and the
    /// engine adds it to the values it may read while deriving the body. Giving
    /// it the element's name would mean one name standing for two things: a
    /// counter the engine may read, and an element it may not. They stay apart
    /// here instead. `#` is not legal in a Python identifier, so the synthetic
    /// name cannot collide with the one the source bound.
    fn walk_collection(&mut self, loop_stmt: &ast::StmtFor, collection: &str) -> Vec<StmtId> {
        let origin = self.origin(loop_stmt);
        let start = self.builder.int(0, origin.clone());
        let length = length_var(collection);
        self.lengths_read.insert(length.clone());
        let stop = self.builder.var(length, origin.clone());
        let counter = self.walk_counter();

        let body = self.block(&loop_stmt.body);
        let Some(stride) = core::num::NonZeroI64::new(1) else {
            unreachable!("1 is non-zero")
        };
        vec![
            self.builder
                .for_range(counter, RangeSpec::new(start, stop, stride), body, origin),
        ]
    }

    /// `for x in [a, b, c]:` - a display, whose length is in the source.
    ///
    /// The counter is synthetic for the same reason as in
    /// [`Translator::walk_collection`]: the target binds an **element**, and
    /// `for x in [1, 'a']` is legal Python, so a target promoted on the strength
    /// of the elements it happened to have would need element type inference to
    /// stay sound.
    ///
    /// The display's own elements are translated first, as statements in front
    /// of the loop. That is where they belong - the display is built once,
    /// before the first iteration - and it is not optional: `for x in [g(n), 2]`
    /// runs `g` exactly once, and a loop that counted the elements while never
    /// translating them would publish a complete bound for a function that
    /// calls something.
    ///
    /// `exact` comes from [`walked_display`]. Where it is false the endpoint is
    /// a refusal *bounded by* the written element count, which the engine reads
    /// as an upper bound and reports as `O` rather than `Theta`.
    fn walk_display(&mut self, loop_stmt: &ast::StmtFor, length: u64, exact: bool) -> Vec<StmtId> {
        let mut statements = self.refusals_of(&loop_stmt.iter);
        let origin = self.origin(loop_stmt);
        let Ok(length) = i64::try_from(length) else {
            statements.push(self.refuse_stmt(Construct::UnboundedIteration, loop_stmt));
            return statements;
        };

        let start = self.builder.int(0, origin.clone());
        let written = self.builder.int(length, origin.clone());
        let stop = if exact {
            written
        } else {
            self.builder.unsupported_expr_bounded(
                Construct::Collection,
                "set or dict display, whose equal elements collapse",
                written,
                origin.clone(),
            )
        };
        let counter = self.walk_counter();

        let body = self.block(&loop_stmt.body);
        let Some(stride) = core::num::NonZeroI64::new(1) else {
            unreachable!("1 is non-zero")
        };
        statements.push(self.builder.for_range(
            counter,
            RangeSpec::new(start, stop, stride),
            body,
            origin,
        ));
        statements
    }

    /// A fresh synthetic loop counter.
    ///
    /// `#` is not legal in a Python identifier, so one of these can never
    /// collide with a name the source bound. Every counted walk over something
    /// that is not an integer range uses one, for the reason
    /// [`Translator::walk_collection`] gives: the target holds a value, the
    /// counter holds a number, and one name may not stand for both.
    fn walk_counter(&mut self) -> VarName {
        let counter = VarName::new(format!("#walk{}", self.walks));
        self.walks += 1;
        counter
    }

    /// `for r in sorted(records):` - a walk over the result of a
    /// length-preserving call, counted by the length of that call's argument.
    ///
    /// # Why the call's own cost is charged **after** the loop
    ///
    /// This is the one ordering decision in `LAN-99` and it is load bearing, so
    /// here is the argument.
    ///
    /// The call is a region, and a region forgets: `Construct::Call` may rebind
    /// a local, and a collection's length variable is volatile besides
    /// ([`landav_its::SourceProgram::is_volatile`]), so charging it in front of
    /// the loop clears `len(records)` from the set of names the engine may read
    /// and the loop loses the very count this ticket exists to derive.
    ///
    /// Charging it after is not a way round that rule; it is the rule applied to
    /// the right state. `sorted(records)` copies `records` into a list and only
    /// then compares, so **the number of values it yields is fixed before any
    /// effect of the call can be observed** - the trip count is a reading of the
    /// state on entry to the statement, which is exactly what a
    /// [`landav_bound::Bound`] over `len(records)` denotes. The region then
    /// forgets everything downstream of the loop, which is where a mutation
    /// performed by a comparison could first be seen. The total is unchanged
    /// either way: the call runs once, and it is charged once, outside the
    /// multiplication.
    ///
    /// The residual is narrow and worth writing down: the loop **body** is
    /// walked with the entry state, so a body that reads `len(records)` while a
    /// comparison inside `sorted` appended to `records` would read a stale
    /// length. Closing that needs the engine to distinguish "before the
    /// iterable" from "after the iterable" within one statement, which the
    /// statement list it walks cannot express today. `LAN-11`.
    fn walk_length(&mut self, loop_stmt: &ast::StmtFor, walk: &LengthWalk) -> Vec<StmtId> {
        let origin = self.origin(loop_stmt);
        let start = self.builder.int(0, origin.clone());
        let length = self.builder.var(
            walk_length(&mut self.lengths_read, &walk.collection),
            origin.clone(),
        );
        // An inexact relation - `set`, whose equal elements collapse - becomes a
        // refusal *bounded by* the argument's length, which the engine reads as
        // an upper bound and reports as `O` rather than `Theta`. The same
        // constructor `walk_display` reaches for, for the same reason, and it is
        // the reason exactness lives in `ResultLength`'s value rather than in a
        // flag beside it.
        let stop = if walk.exact {
            length
        } else {
            self.builder.unsupported_expr_bounded(
                Construct::Collection,
                "a callee whose result collapses equal elements",
                length,
                origin.clone(),
            )
        };
        let counter = self.walk_counter();

        let body = self.block(&loop_stmt.body);
        let Some(stride) = core::num::NonZeroI64::new(1) else {
            unreachable!("1 is non-zero")
        };
        let mut statements = vec![self.builder.for_range(
            counter,
            RangeSpec::new(start, stop, stride),
            body,
            origin,
        )];
        // The call itself: `sorted` is n log n and stays a hole, `enumerate` is
        // constant and is discharged by its signature row. Whichever it is, the
        // callee is named where a reader can find it and an unknown call written
        // inside it - `sorted(expensive(records))` - is named beside it.
        statements.extend(self.refusals_of(&loop_stmt.iter));
        statements
    }

    /// A `range` endpoint, with the cost of producing it deferred to
    /// `trailing`.
    ///
    /// Ordinary endpoints translate exactly as they always did and defer
    /// nothing. The one exception is `len(<a length-preserving call>)`, which
    /// reads as the argument's length variable - so that `LAN-89`'s
    /// `for i in range(len(...))` idiom gets the relation too - and whose
    /// callees are charged after the loop for the reason
    /// [`Translator::walk_length`] gives at length.
    fn endpoint(&mut self, expr: &Expr, trailing: &mut Vec<StmtId>) -> ExprId {
        let Some((walk, measured)) = self.measured_length(expr) else {
            return self.expression(expr);
        };
        let origin = self.origin(expr);
        let length = self.builder.var(
            walk_length(&mut self.lengths_read, &walk.collection),
            origin.clone(),
        );
        let reading = if walk.exact {
            length
        } else {
            self.builder.unsupported_expr_bounded(
                Construct::Collection,
                "a callee whose result collapses equal elements",
                length,
                origin,
            )
        };
        trailing.extend(self.refusals_of(measured));
        reading
    }

    /// `len(x)` where `x`'s length is known through a relation rather than
    /// because `x` is a collection parameter.
    ///
    /// Returns the relation and the expression whose cost still has to be
    /// charged. `len(items)` for a bare collection parameter is deliberately
    /// **not** matched here: [`length_of_collection`] already reads it as a
    /// variable, it costs nothing, and there is nothing to charge.
    fn measured_length<'e>(&self, expr: &'e Expr) -> Option<(LengthWalk, &'e Expr)> {
        let Expr::Call(call) = expr else {
            return None;
        };
        let Expr::Name(callee) = call.func.as_ref() else {
            return None;
        };
        if callee.id.as_str() != "len" || !call.arguments.keywords.is_empty() {
            return None;
        }
        // A *call* whose length is known, and nothing else. `len(items)` for a
        // bare collection parameter is [`length_of_collection`]'s, which reads
        // it as a variable and charges nothing - translating it here instead
        // would refuse `items` as `non-integer-value` for its value, which is
        // not the question `len` asks.
        let [measured @ Expr::Call(_)] = call.arguments.args.as_slice() else {
            return None;
        };
        // `len` itself is matched by name, exactly as `length_of_collection`
        // matches it and on the same trust the `int` annotation already gets.
        // The *inner* callee goes through the pack and its shadowing gate.
        self.walked_length(measured).map(|walk| (walk, measured))
    }

    /// The length relation an iterable's element count is known by, if any.
    ///
    /// # The relation is conditional on the ARGUMENT, never on the callee's name
    ///
    /// `enumerate(x)` yields `len(x)` pairs only when `x` has a length to yield.
    /// So this descends: a bare collection parameter is the base case, a
    /// declared row over an argument that is itself one of these composes, and
    /// anything else answers `None`: a generator, a comprehension, a local, an
    /// unknown callee. A row keyed on the name alone would fire on
    /// `enumerate(stream())` and publish an equality for a count nothing knows.
    ///
    /// Exactness is conjunctive: one `at-most` anywhere in the chain makes the
    /// whole reading an upper bound, because `set` of a `sorted` holds at most
    /// as many values as the original and possibly fewer.
    ///
    /// # Argument 0 is the receiver for a method
    ///
    /// `d.items()` has as many values as `d`, and `len(d.items()) == len(d)`
    /// needs no vocabulary beyond "argument 0". This is where a pack row first
    /// bites on a bare attribute: [`Translator::declaration_for`] refuses to
    /// resolve a method's *cost*, because a row keyed `items` matches any
    /// object's `.items()` and the receiver's class is something this analysis
    /// has never seen. The length claim is admitted where the cost claim is not,
    /// and the difference is the gate rather than the row: the receiver has to
    /// be a collection the caller supplied.
    ///
    /// Iterative rather than recursive: each step descends strictly into a
    /// subexpression, so it terminates, and expression depth is capped at ten
    /// thousand - deep enough that a recursive version would risk the stack.
    fn walked_length(&self, iterable: &Expr) -> Option<LengthWalk> {
        let mut node = iterable;
        let mut exact = true;
        loop {
            if let Some(collection) = walked_collection(node, &self.collections) {
                return Some(LengthWalk { collection, exact });
            }
            let Expr::Call(call) = node else {
                return None;
            };
            // A keyword argument means this is some other spelling of the call
            // than the one the row was written for.
            if !call.arguments.keywords.is_empty() {
                return None;
            }
            let (callee, receiver) = match call.func.as_ref() {
                Expr::Name(name) => (name.id.as_str(), None),
                Expr::Attribute(attribute) => {
                    (attribute.attr.as_str(), Some(attribute.value.as_ref()))
                }
                _ => return None,
            };
            let relation = self
                .pack
                .length_relation(callee, |name| self.is_shadowed(name))?;
            let argument = match receiver {
                // A method row's argument 0 is its receiver, and the row was
                // written for the no-argument spelling: `d.items()`, never
                // `d.items(something)`.
                Some(receiver) if call.arguments.args.is_empty() => receiver,
                Some(_) => return None,
                None => match call.arguments.args.as_slice() {
                    [only] => only,
                    _ => return None,
                },
            };
            exact = exact && relation.is_exact();
            node = argument;
        }
    }

    fn for_loop(&mut self, loop_stmt: &ast::StmtFor) -> Vec<StmtId> {
        if !loop_stmt.orelse.is_empty() {
            return vec![self.refuse_stmt_detailed(
                Construct::ExceptionalControlFlow,
                "for ... else",
                loop_stmt,
            )];
        }
        // How many times a `for` runs is a property of the **iterable**, and no
        // property of the target bears on it: `for a, b in pairs` yields one
        // value per element of `pairs` exactly as `for x in pairs` does, and
        // then takes that element apart. So a tuple, a list or a starred target
        // is counted rather than refused, and it binds nothing - `a` and `b`
        // hold pieces of an element, an element of a `list` may be a string, and
        // [`landav_its::VarName`] promises a mathematical integer. They are in
        // exactly the position `x` is already in for `for x in items`, which
        // `walk_collection` counts through a synthetic `#walk` counter without
        // mentioning the target at all. `integer_names` dooms every name in the
        // tree (`written_names` already recurses through `Tuple`, `List` and
        // `Starred`), so a read of one keeps refusing as `non-integer-value`.
        // `LAN-99`.
        //
        // A subscript or an attribute target - `for a[i] in xs` - is a *write
        // through an object*, which is a different question with a different
        // answer, and it stays refused.
        let target = match loop_stmt.target.as_ref() {
            Expr::Name(name) => Some(name.id.as_str()),
            Expr::Tuple(_) | Expr::List(_) | Expr::Starred(_) => None,
            _ => return vec![self.refuse_stmt(Construct::ComplexAssignmentTarget, loop_stmt)],
        };
        let Some(arguments) = range_arguments(&loop_stmt.iter) else {
            // Walking a collection **parameter** is counted by its length.
            // `LAN-89`.
            if let Some(collection) = walked_collection(&loop_stmt.iter, &self.collections) {
                return self.walk_collection(loop_stmt, &collection);
            }
            // Walking the result of a **length-preserving call** is counted by
            // the length of that call's argument. `LAN-99`.
            if let Some(walk) = self.walked_length(&loop_stmt.iter) {
                return self.walk_length(loop_stmt, &walk);
            }
            // Walking a **display** is counted by how many values it holds,
            // which is written in the source. `LAN-91`.
            if let Some((length, exact)) = walked_display(&loop_stmt.iter) {
                return self.walk_display(loop_stmt, length, exact);
            }
            // Iteration over any other container, a generator, `zip`: all need a
            // size model this fragment does not have. The iterable is still
            // translated, because it is still *evaluated*: a call written in it
            // is a call this program issues, and leaving it out of every arena
            // makes it invisible to the refusal ledger and to the walk alike.
            // Measured before `LAN-99`, `for r in sorted(expensive(records))`
            // named neither callee anywhere.
            let mut statements = self.refusals_of(&loop_stmt.iter);
            statements.push(self.refuse_stmt(Construct::UnboundedIteration, loop_stmt));
            return statements;
        };
        // A counter this pass could not prove integral does **not** refuse the
        // loop. Refusing it here reported `non-integer-value` on the `for` line,
        // naming a variable the user did not write while never naming the
        // `attribute` or `subscript` in the endpoint that actually caused it -
        // so the construct was invisible to the per-construct ledger. Worse, it
        // returned before the body was lowered, so the body and any counted loop
        // inside it left the program altogether.
        //
        // The loop is built instead, with a synthetic counter, exactly as
        // [`Translator::walk_collection`] does and for the same reason: the trip
        // count is a property of the range and not of the target, so it is still
        // arithmetic, while a name the fragment cannot vouch for must not become
        // a `landav_its::VarName` the engine may read. Whatever refused in the
        // endpoint is translated below and charged where it stands, and a read
        // of the target inside the body keeps refusing as it always did.
        let counter = match target {
            Some(name) if self.integers.contains(name) => VarName::new(name),
            _ => self.walk_counter(),
        };

        let origin = self.origin(loop_stmt);
        // The cost of producing an endpoint, charged **after** the loop. See
        // [`Translator::endpoint`], which is the only thing that ever fills it.
        let mut trailing: Vec<StmtId> = Vec::new();
        let (start, stop, step) = match arguments {
            [stop] => {
                let zero = self.builder.int(0, origin.clone());
                (zero, self.endpoint(stop, &mut trailing), 1_i64)
            }
            [start, stop] => (
                self.expression(start),
                self.endpoint(stop, &mut trailing),
                1_i64,
            ),
            [start, stop, step] => {
                let Some(literal) = literal_step(step) else {
                    // The sign of the step decides which way the guard points,
                    // so a step this cannot read is a guard it cannot write.
                    return vec![self.refuse_stmt_detailed(
                        Construct::UnboundedIteration,
                        "range step is not a non-zero literal",
                        loop_stmt,
                    )];
                };
                (
                    self.expression(start),
                    self.endpoint(stop, &mut trailing),
                    literal,
                )
            }
            _ => return vec![self.refuse_stmt(Construct::UnboundedIteration, loop_stmt)],
        };

        let Some(stride) = core::num::NonZeroI64::new(step) else {
            return vec![self.refuse_stmt_detailed(
                Construct::UnboundedIteration,
                "range step is zero",
                loop_stmt,
            )];
        };

        let body = self.block(&loop_stmt.body);
        let mut statements = vec![self.builder.for_range(
            counter,
            RangeSpec::new(start, stop, stride),
            body,
            origin,
        )];
        statements.extend(trailing);
        statements
    }

    /// A statement that is just an expression.
    fn bare_expression(&mut self, bare: &ast::StmtExpr) -> Vec<StmtId> {
        // A string constant on its own is a docstring, not a value. Treating it
        // as one would refuse every documented function in the corpus.
        if matches!(
            bare.value.as_ref(),
            Expr::StringLiteral(_) | Expr::EllipsisLiteral(_)
        ) {
            return Vec::new();
        }
        // Anything else is translated; if it is pure arithmetic it is a no-op,
        // and if it is not, the refusals it produces become statements **in
        // this body, at this position**. That is the whole of `LAN-87`'s
        // coverage claim: a bare `f(n)` is where the calls in the corpus live,
        // and a refusal charged inside the loop that runs it costs once per
        // iteration rather than once.
        //
        // `Extent::Statement` on the first of them, because here the region
        // really is the statement: unlike `return f(n)` or `x = f(n)`, there is
        // no other node in the arena to charge the step that executing this line
        // costs. Any further refusals are fragments of the same statement, which
        // executes once however many of them it contains.
        self.evaluate(bare.value.as_ref(), 0)
    }

    /// Translates an expression evaluated for its effect, splitting a
    /// conditional expression into a branch.
    ///
    /// The statement counterpart of [`Translator::bind_expression`], and it
    /// exists for the same reason: `f() if c else g()` runs one of two calls,
    /// and a refusal list would charge both. See that method for the argument.
    fn evaluate(&mut self, value: &Expr, depth: u32) -> Vec<StmtId> {
        if let Expr::If(ternary) = value
            && depth < MAX_TERNARY_DEPTH
        {
            let cond = self.condition(&ternary.test);
            let then_body = self.evaluate(&ternary.body, depth + 1);
            let else_body = self.evaluate(&ternary.orelse, depth + 1);
            let origin = self.origin(ternary);
            return vec![self.builder.if_else(cond, then_body, else_body, origin)];
        }
        self.hoisted(Extent::Statement, true, |this| {
            let _ = this.expression(value);
        })
    }

    /// The statements that record what `value` refuses, without leaving any of
    /// its nodes in the program.
    ///
    /// # Why the nodes must not be left behind
    ///
    /// A translated-and-discarded expression is an **orphan**: it sits in the
    /// arena with nothing in the statement tree pointing at it.
    /// [`landav_its::lower`] copes, because it scans the arenas - but a
    /// consumer that derives a *cost* has to walk the control structure, and it
    /// cannot place a node the walk never reaches. It has no sound charge for
    /// one either: charged at the top level, an orphan that really belonged in
    /// a loop body is counted once instead of once per iteration, which
    /// understates.
    ///
    /// So the translation happens against a scratch program that is thrown
    /// away, and every refusal it found is re-emitted here as a statement at
    /// the same position, naming the same construct with the same detail. The
    /// refusal ledger [`landav_its::lower`] produces is unchanged; what changes
    /// is that the node is now somewhere a walk can find it.
    fn refusals_of(&mut self, value: &Expr) -> Vec<StmtId> {
        self.hoisted(Extent::Fragment, false, |this| {
            let _ = this.expression(value);
        })
    }

    /// The statements that record what `value` **costs**, for a position that
    /// reads none of it.
    ///
    /// [`Translator::refusals_of`] with the value question dropped as well as
    /// the nodes. The difference is one construct family - a boolean, a
    /// comparison or a ternary, which have no value the fragment can hold but
    /// whose *cost* is entirely their operands' - and the positions that
    /// qualify are the ones with no value slot to fill: `return a and b` and a
    /// bare `a and b` line. See [`Translator::value_discarded`].
    fn discarded_cost_of(&mut self, value: &Expr) -> Vec<StmtId> {
        self.hoisted(Extent::Fragment, true, |this| {
            let _ = this.expression(value);
        })
    }

    /// Runs `translate` against a scratch program and returns its refusals as
    /// statements. See [`Translator::refusals_of`].
    ///
    /// `first` is the [`Extent`] of the leading refusal, and it is the only one
    /// a caller ever has a choice about. A refusal lifted out of a `return`, an
    /// assignment or an augmented assignment is a **fragment**: the statement it
    /// came from is in the arena beside it and pays its own step. A refusal
    /// lifted out of a bare expression statement is the **statement**, because
    /// nothing else stands for that line. Whichever it is, only the first can be
    /// it - a statement executes once no matter how many unanalysable parts it
    /// has - so the rest are fragments.
    ///
    /// `value_discarded` says whether anything at all reads the expression's
    /// value; see [`Translator::value_discarded`] for why that is a separate
    /// question from translating into a scratch builder.
    fn hoisted(
        &mut self,
        first: Extent,
        value_discarded: bool,
        translate: impl FnOnce(&mut Self),
    ) -> Vec<StmtId> {
        // Every node `translate` builds carries its own position, so this
        // fallback origin is never the one reported.
        let scratch =
            SourceProgramBuilder::new("<discarded>", Origin::new("<discarded>"), Vec::new());
        let kept = std::mem::replace(&mut self.builder, scratch);
        let outer = core::mem::replace(&mut self.discarding, true);
        let outer_value = core::mem::replace(&mut self.value_discarded, value_discarded);
        translate(self);
        self.discarding = outer;
        self.value_discarded = outer_value;
        let scratch = std::mem::replace(&mut self.builder, kept);
        let discarded = scratch.build(Vec::new());

        if discarded.overflowed() {
            // The scratch ran out of arena, so its refusals are short and this
            // program is missing at least one. Refusing beats reporting a
            // truncated ledger.
            self.builder.mark_overflowed();
        }
        if discarded.conceals_a_call() {
            // And so does a call the scratch could not account for. Losing this
            // on the way across would publish exactly the confident under-count
            // `LAN-97` closed, for every value hoisted out of a binding.
            self.builder.mark_concealed_call();
        }
        let refusals: Vec<_> = discarded.unsupported_nodes().collect();
        refusals
            .into_iter()
            .enumerate()
            .map(|(position, node)| {
                let extent = if position == 0 {
                    first
                } else {
                    Extent::Fragment
                };
                // A declared node stays declared on the way across. Losing the
                // declaration here would turn every bare `isinstance(x, int)`
                // line back into a hole, which is where they all are.
                match node.declared() {
                    Some(effect) => self.builder.declared_stmt(
                        node.construct(),
                        node.detail().cloned(),
                        extent,
                        effect,
                        node.origin().clone(),
                    ),
                    // And so does what the node said it may change, for the
                    // same reason: a refused binding that lost its write set
                    // on the way across would forget the frame again.
                    None => self.builder.unsupported_stmt_writing(
                        node.construct(),
                        node.detail().cloned(),
                        extent,
                        node.writes().clone(),
                        node.origin().clone(),
                    ),
                }
            })
            .collect()
    }

    /// What the signature pack declares about this call site, if anything.
    ///
    /// # Four conditions, and every one of them is load bearing
    ///
    /// 1. **Nothing reads the value.** Either the nodes are going to a scratch
    ///    builder ([`Translator::discarding`]) or the call is the subject of a
    ///    truth test ([`Translator::truth_test`]). `x = isinstance(a, b)` is
    ///    neither: it names a value, and this fragment has none for a `bool`, so
    ///    a declared node there would be read as the zero `expr_poly` hands out
    ///    for an `Unsupported` node.
    /// 2. **The callee is a bare name.** `x.append(1)` is a method on an object
    ///    whose class this analysis has never seen; matching *any* object's
    ///    `.decode` against a row keyed `decode` would be a far weaker claim
    ///    than matching a module-level `isinstance` against one keyed
    ///    `isinstance`. The pack's method rows are refusals and stay documentary.
    /// 3. **The name is not bound in this module or this function.** See
    ///    [`bindings_of`].
    /// 4. **Every argument is accounted for.** This is the condition the
    ///    soundness of the whole ticket turns on: an unresolved call *denotes
    ///    omega*, which covers for anything hiding inside it, and resolving the
    ///    call takes that cover away. See [`Self::arguments_are_accounted`].
    ///
    /// # `getattr` is the one arity check, and it is a Python fact
    ///
    /// The pack says what a callee costs; which *spellings* of a call site are
    /// that callee is the frontend's question, because arity and keywords are
    /// language grammar. `getattr(x, name)` is one attribute lookup;
    /// `getattr(x, name, default)` is that plus a caught `AttributeError` and a
    /// third expression, and the row was written for the two-argument form.
    fn declaration_for(&mut self, call: &ast::ExprCall) -> Option<DeclaredEffect> {
        if !(self.discarding || self.truth_test) {
            return None;
        }
        // `LAN-113`: `self.m(...)` where `m` is a constant-cost method defined
        // in this class body. Condition 2 above says a method on an unknown
        // receiver is never resolved against a *row*; this is the one receiver
        // whose class is known - the class this very function is in - and the
        // cost is not a row at all but the sibling's own derived bound. The
        // receiver must be this method's first parameter and must not have
        // been rebound in the body (`self = other` is not our class any more),
        // and the arguments must be accounted for exactly as for a row.
        if let Some(effect) = self.sibling_declaration(call) {
            if !self.arguments_are_accounted(call) {
                return None;
            }
            return Some(effect);
        }
        // `LAN-128`: a callee reached through an imported module - `os.getcwd()`,
        // `threading.Lock()` - or a name a `from` import bound, looked up in
        // the pack under what the import says it is. The receiver or the name
        // has to be bound exactly once in the module, by that import, and not
        // rebound in this body; a name with any other meaning gets no row.
        if let Some(qualified) = self.imported_callee(call) {
            let row = self.pack.signature(&qualified, |_| false)?;
            if !self.arguments_are_accounted(call) {
                return None;
            }
            return Some(effect_of(row));
        }
        // `LAN-134`: a method on a receiver this function knows is a concrete
        // builtin collection - `xs.append(v)` for `xs: list`. Placed after the
        // two branches above because neither can match an `xs.append`: a
        // sibling call's receiver is `self`, and an imported callee's is a
        // module name.
        if let Some((row, field)) = self.collection_method_row(call) {
            // The effect is taken first so the row's borrow of `self` ends
            // before the field is recorded below.
            let effect = effect_of(row);
            if !self.arguments_are_accounted(call) {
                return None;
            }
            if let Some(field) = field {
                self.collection_fields.insert(field);
            }
            return Some(effect);
        }
        let Expr::Name(callee) = call.func.as_ref() else {
            return None;
        };
        let callee = callee.id.as_str();
        if callee == "getattr"
            && (call.arguments.args.len() != 2 || !call.arguments.keywords.is_empty())
        {
            return None;
        }
        let row = self.pack.signature(callee, |name| self.is_shadowed(name))?;
        if !self.arguments_are_accounted(call) {
            return None;
        }
        Some(effect_of(row))
    }

    /// The pack key for a call through an import, if it is one. `LAN-128`.
    ///
    /// `os.getcwd()` with `import os` is `os.getcwd`; `osp.join()` with
    /// `import os.path as osp` is `os.path.join`; `getcwd()` with `from os
    /// import getcwd` is `os.getcwd`. The bound name must be in the module's
    /// once-bound imports and must not be rebound in this function: `os =
    /// fake()` in the body makes `os.getcwd` someone else's.
    fn imported_callee(&self, call: &ast::ExprCall) -> Option<String> {
        let rebound = self.rebound.as_ref()?;
        match call.func.as_ref() {
            Expr::Attribute(method) => {
                let Expr::Name(receiver) = method.value.as_ref() else {
                    return None;
                };
                let receiver = receiver.id.as_str();
                if rebound.contains(receiver) {
                    return None;
                }
                let module = self.imports.get(receiver)?;
                Some(format!("{module}.{}", method.attr))
            }
            Expr::Name(callee) => {
                let callee = callee.id.as_str();
                if rebound.contains(callee) {
                    return None;
                }
                self.imports.get(callee).cloned()
            }
            _ => None,
        }
    }

    /// The declared effect of `call` if it is `<receiver>.m(...)` on a
    /// constant-cost sibling of this class. `LAN-113`.
    ///
    /// Keyed by definition site through the qualified name `Class.m`: an
    /// inherited `m` has no entry, so the call stays a hole, and an `m` from
    /// a different class with the same name is a different key.
    fn sibling_declaration(&mut self, call: &ast::ExprCall) -> Option<DeclaredEffect> {
        let siblings = self.siblings?;
        let key = match call.func.as_ref() {
            // `LAN-129`: a bare name the module binds once, by a `def`, that
            // this function neither takes as a parameter nor rebinds. The
            // table holds it under that bare name.
            Expr::Name(callee) => {
                let callee = callee.id.as_str();
                if !self.module_functions.contains(callee)
                    || self.parameters.iter().any(|p| p == callee)
                    || self
                        .rebound
                        .as_ref()
                        .is_none_or(|names| names.contains(callee))
                {
                    return None;
                }
                callee.to_owned()
            }
            Expr::Attribute(method) => {
                let class = self.class?;
                let receiver = self.receiver.as_deref()?;
                let Expr::Name(value) = method.value.as_ref() else {
                    return None;
                };
                if value.id.as_str() != receiver {
                    return None;
                }
                // `self` rebound in the body is some other object by the time
                // it is called on; `rebound` being unknown refuses, exactly as
                // it refuses a method row's receiver.
                if self
                    .rebound
                    .as_ref()
                    .is_none_or(|names| names.contains(receiver))
                {
                    return None;
                }
                format!("{class}.{}", method.attr.as_str())
            }
            _ => return None,
        };
        match siblings.cost_of(&key)? {
            SiblingCost::Constant(effect) => Some(*effect),
            SiblingCost::Exact { bound, params } => {
                let composed = self.compose_sibling(call, bound, params, &[])?;
                let index = u32::try_from(self.composed.len()).unwrap_or(u32::MAX);
                self.composed.push(Composed::new(composed, Vec::new()));
                // The same answers as a constant sibling: a method call cannot
                // rebind the caller's locals, and may mutate `self`.
                Some(DeclaredEffect::composed(index, false, true))
            }
            // `LAN-126`: the same, and the sibling's regions come along. They
            // are minted as this function's own regions by the engine, which
            // is the one place that hands out hole variables.
            SiblingCost::Partial {
                bound,
                params,
                holes,
            } => {
                let composed = self.compose_sibling(call, bound, params, holes)?;
                let index = u32::try_from(self.composed.len()).unwrap_or(u32::MAX);
                self.composed.push(Composed::new(composed, holes.clone()));
                Some(DeclaredEffect::composed(index, false, true))
            }
        }
    }

    /// `bound`, a sibling's exact bound over its own `params`, rewritten into
    /// this function's variables by `call`'s arguments - or `None` if any
    /// variable the bound mentions cannot be mapped to a size this function
    /// can read. `LAN-116`.
    ///
    /// # What maps, and what refuses
    ///
    /// Only positional arguments, one per sibling parameter, no keywords: the
    /// sibling's parameter list is the only thing this function knows about
    /// the callee's shape, and defaults or `**kwargs` would be a guess. For
    /// each variable the bound mentions - `n` for an integer parameter, or
    /// `len(items)` for a collection one - the argument in that position must
    /// be a size this function can already read: an integer **parameter** of
    /// its own (a name it never rebinds; a loop counter or a local is refused,
    /// because it is not a variable the engine names), a collection parameter
    /// of its own for a length, or an integer literal. Anything else - an
    /// expression, a call, a local, a parameter of the wrong kind - refuses
    /// the whole composition and the call stays a hole, never a bound with a
    /// variable this function cannot name.
    ///
    /// A variable the bound mentions that is not one of the sibling's
    /// parameters at all (a synthetic counter that leaked, a global) refuses
    /// for the same reason.
    fn compose_sibling(
        &self,
        call: &ast::ExprCall,
        bound: &landav_bound::Bound,
        params: &[String],
        holes: &[InheritedHole],
    ) -> Option<landav_bound::Bound> {
        if !call.arguments.keywords.is_empty() || call.arguments.args.len() != params.len() {
            return None;
        }
        let rebound = self.rebound.as_ref()?;
        let mut result = bound.clone();
        for var in bound.vars() {
            // `LAN-126`: a sibling's hole variable is not a parameter to map.
            // It stays in the bound for the engine to replace with a fresh
            // region of this function.
            if holes.iter().any(|hole| hole.var == *var.symbol()) {
                continue;
            }
            let name = var.symbol().as_str();
            let (position, as_length) = match params.iter().position(|p| p == name) {
                Some(position) => (position, false),
                None => {
                    let inner = name.strip_prefix("len(")?.strip_suffix(')')?;
                    (params.iter().position(|p| p == inner)?, true)
                }
            };
            let replacement = match &call.arguments.args[position] {
                Expr::Name(argument) => {
                    let argument = argument.id.as_str();
                    if as_length {
                        if !self.collections.contains(argument) {
                            return None;
                        }
                        landav_bound::Bound::var(format!("len({argument})"))
                    } else {
                        if !self.integers.contains(argument) || rebound.contains(argument) {
                            return None;
                        }
                        landav_bound::Bound::var(argument)
                    }
                }
                literal if !as_length && is_integral_literal(literal) => {
                    let value = integer_value(literal)?;
                    landav_bound::Bound::constant(u64::try_from(value).ok()?)
                }
                _ => return None,
            };
            result = result.subst(&var, &replacement);
        }
        Some(result)
    }

    /// What a call the pack cannot *resolve* may nevertheless change in this
    /// frame. `LAN-103`.
    ///
    /// [`Translator::declaration_for`] answers for a callee whose cost is a
    /// constant; the node stops being a hole. This answers for the rest: a row
    /// that says the callee cannot rebind a local of the caller's frame - which
    /// is every row in the pack, `list` and `sorted` and `split` included -
    /// while saying nothing it can bound about the cost. The call stays a hole
    /// and denotes omega; what it no longer does is forget the frame, so
    /// `directories = list(...)` above `for d in directories_list` no longer
    /// costs that loop its trip count. Measured: 13 of the 42 typed-corpus
    /// loops still uncounted after `LAN-100` were blocked by exactly this.
    ///
    /// # What the row does not cover, and the scan does
    ///
    /// The row speaks for the callee. An operand the fragment did not
    /// translate - the receiver, an argument that reaches no call - may hide a
    /// walrus or a call to a closure over this frame, and the row knows nothing
    /// about that. Those are scanned as any refused expression's interior is
    /// ([`effect_of_untranslated`]); an argument that reaches a call is its own
    /// node with its own answer and is not scanned twice.
    ///
    /// `mutates_arguments` is carried through as the object half of the answer
    /// and is `true` for every row today: `list(x)` runs `x.__iter__`, which is
    /// user code, so a collection's length read on entry still goes.
    fn writes_of_call(&self, call: &ast::ExprCall) -> Writes {
        let Some(row) = self.row_for(call) else {
            return Writes::unstated();
        };
        if row.rebinds_locals {
            return Writes::unstated();
        }
        let untranslated = core::iter::once(call.func.as_ref()).chain(
            call_arguments(call).into_iter().filter(|argument| {
                !reaches_a_call(
                    argument,
                    &self.integers,
                    &self.collections,
                    self.discarding,
                    self.value_discarded,
                )
            }),
        );
        if rebinds_the_frame(untranslated) {
            return Writes::unstated();
        }
        if row.mutates_arguments {
            Writes::at_most([])
        } else {
            Writes::only([])
        }
    }

    /// The **resolvable** pack row for a method on a concrete collection
    /// receiver. `LAN-134`.
    ///
    /// # Why this is not [`Self::row_for`] with a different accessor
    ///
    /// Two differences, and both are about the row being *resolvable* rather
    /// than merely present.
    ///
    /// The receiver must be annotated with a **concrete** builtin.
    /// [`Self::row_for`] accepts a protocol annotation too, and is right to:
    /// its caller narrows the writes of a call that stays a hole, and on that
    /// question a `MutableSequence` behaves like a `list`. Here the row prices
    /// the call, and on a protocol the method *is* user code - a
    /// `MutableSequence.append` may do anything at all - so a row resolving
    /// there would publish a bound the program exceeds. This is the first
    /// admitted row matched on a receiver, so this distinction has never had
    /// to be made before.
    ///
    /// And the lookup goes through [`SignaturePack::signature`], which applies
    /// the admissibility gate, rather than `row`, which does not. The
    /// shadowing predicate is `|_| false` on purpose: `xs.append` is an
    /// attribute of whatever `xs` holds, so a module-level `def append` does
    /// not make it something else, which is exactly the opposite of the rule a
    /// bare `append(...)` would need.
    fn collection_method_row(&self, call: &ast::ExprCall) -> Option<(&Signature, Option<String>)> {
        let Expr::Attribute(method) = call.func.as_ref() else {
            return None;
        };
        let field = match method.value.as_ref() {
            // `xs.append(v)` for an annotated parameter. `LAN-134`.
            Expr::Name(receiver) => {
                let receiver = receiver.id.as_str();
                if !self.concrete_collections.contains(receiver) {
                    return None;
                }
                // A rebound receiver holds something else by the time this
                // line runs, and the annotation describes what the caller
                // passed.
                if self
                    .rebound
                    .as_ref()
                    .is_none_or(|names| names.contains(receiver))
                {
                    return None;
                }
                None
            }
            // `self.items.append(v)` for a field the class only ever stores a
            // builtin collection into. `LAN-127`.
            Expr::Attribute(_) => Some(self.collection_field(method.value.as_ref())?),
            _ => return None,
        };
        let row = self.pack.signature(method.attr.as_str(), |_| false)?;
        Some((row, field))
    }

    /// The field name, when `receiver` is a `self.attr` this class only ever
    /// stores one kind of builtin collection into. `LAN-127`.
    ///
    /// # Why a field can be trusted where a parameter has to be annotated
    ///
    /// The two paths reach the same conclusion from opposite directions. For a
    /// parameter the kind is a *claim the caller makes*, so an annotation is
    /// required and a protocol one is not enough. For a field the kind is
    /// something this module can **read**: `self.rows = []` is a list, said by
    /// the program rather than about it, and the only question is whether
    /// anything else ever stores anything different.
    ///
    /// That question is what [`StoreFacts::field_kind`] answers over the
    /// class's chain, and what it cannot answer is the premise: a subclass in
    /// another module, or a caller assigning the attribute from outside, is
    /// beyond any same-module scan. `LAN-120`'s `plain-attribute-store` draws
    /// its line in exactly the same place.
    fn collection_field(&self, receiver: &Expr) -> Option<String> {
        if !self.instance_method {
            return None;
        }
        let class = self.class?;
        let holder = self.receiver.as_deref()?;
        let Expr::Attribute(field) = receiver else {
            return None;
        };
        let Expr::Name(name) = field.value.as_ref() else {
            return None;
        };
        if name.id.as_str() != holder {
            return None;
        }
        // `self = other` makes the rest of the body some other object, whose
        // class nothing here has read.
        if self
            .rebound
            .as_ref()
            .is_none_or(|names| names.contains(holder))
        {
            return None;
        }
        let attr = field.attr.as_str();
        self.stores.field_kind(class, attr)?;
        Some(attr.to_owned())
    }

    /// The pack row for a call site, resolvable or not.
    ///
    /// A bare name matches under `LAN-94`'s rule: not bound in this module or
    /// this function. A method matches under `LAN-99`'s: the receiver is a
    /// parameter annotated with the builtin the row was written for, and -
    /// the part `LAN-99` did not need, because a rebound receiver has no known
    /// length either way - never rebound here, so it still holds what the
    /// caller passed. `obj.copy()` on an unannotated `obj` matches nothing.
    fn row_for(&self, call: &ast::ExprCall) -> Option<&Signature> {
        if let Some(qualified) = self.imported_callee(call) {
            return self.pack.row(&qualified);
        }
        match call.func.as_ref() {
            Expr::Name(callee) => {
                let callee = callee.id.as_str();
                if self.is_shadowed(callee) {
                    return None;
                }
                self.pack.row(callee)
            }
            Expr::Attribute(method) => {
                let Expr::Name(receiver) = method.value.as_ref() else {
                    return None;
                };
                let receiver = receiver.id.as_str();
                let rebound = self
                    .rebound
                    .as_ref()
                    .is_none_or(|names| names.contains(receiver));
                if !self.collections.contains(receiver) || rebound {
                    return None;
                }
                self.pack.row(method.attr.as_str())
            }
            _ => None,
        }
    }

    /// Whether `name` means something in this source other than the builtin.
    ///
    /// A scope whose bindings could not be enumerated answers `true` for every
    /// name, which disqualifies every signature. Failing closed costs coverage
    /// and never soundness.
    fn is_shadowed(&self, name: &str) -> bool {
        self.shadowed
            .as_ref()
            .is_none_or(|names| names.contains(name))
    }

    /// Whether every argument of `call` either costs nothing or is translated.
    ///
    /// # The cover that resolving a call removes
    ///
    /// `isinstance(x, obj.kind)` reports one `call` region today, and that
    /// region denotes `omega`: it dominates whatever the attribute access costs,
    /// so nothing is lost by not translating `obj.kind`. Declare `isinstance` a
    /// constant and the cover is gone - the function becomes a complete bound
    /// with a `property` getter missing from it, which is a bound below the
    /// truth.
    ///
    /// [`expression_children`] translates exactly the arguments that **reach a
    /// call**, for a measured reason recorded there, and widening that for every
    /// call site is not this ticket's change to make. So the rule here is the
    /// other way round: an argument that is not translated must be one that
    /// costs nothing, and a call site with any other kind of argument keeps its
    /// hole.
    ///
    /// A name and a literal cost nothing; a tuple or list of them costs nothing
    /// either, which is what `isinstance(x, (int, str))` needs. Everything else
    /// costs something or runs user code - an attribute runs a `property`, a
    /// subscript runs a `__getitem__`, an f-string runs `__format__` - and is
    /// refused here rather than assumed free.
    fn arguments_are_accounted(&self, call: &ast::ExprCall) -> bool {
        call_arguments(call).into_iter().all(|argument| {
            costs_nothing(argument)
                || reaches_a_call(
                    argument,
                    &self.integers,
                    &self.collections,
                    self.discarding,
                    self.value_discarded,
                )
                // `LAN-114`: an attribute or subscript argument is accounted
                // too, because descending into it (see `expression_children`)
                // leaves its cost named as one region in the arena.
                // `isinstance(x, self.klass)` declares, with `self.klass` an
                // `attribute` region, so the loop below keeps its count
                // (`LAN-103`).
                || placeable_without_value_read(argument, &self.collections)
                // `LAN-115`: a format string over names and constants -
                // `f"expected {t}"`, `"bad %s" % name` - is constant work, as
                // free as the string literal `ValueError("bad")` already is. It
                // is accounted and, like a `costs_nothing` argument, never
                // descended into, so its interpolations are not value-read.
                || format_is_constant(argument)
        })
    }

    fn refuse_stmt<T: Ranged>(&mut self, construct: Construct, node: &T) -> StmtId {
        let origin = self.origin(node);
        self.builder.unsupported_stmt(construct, origin)
    }

    fn refuse_stmt_detailed<T: Ranged>(
        &mut self,
        construct: Construct,
        detail: &str,
        node: &T,
    ) -> StmtId {
        let origin = self.origin(node);
        self.builder
            .unsupported_stmt_detailed(construct, detail, origin)
    }

    // -- conditions ---------------------------------------------------------

    /// Translates a condition, worklist-driven.
    fn condition(&mut self, root: &Expr) -> CondId {
        let ordered = postorder(root, condition_children);
        let mut built: HashMap<usize, CondId> = HashMap::new();

        for node in ordered {
            let id = self.build_condition(node, &built);
            built.insert(std::ptr::from_ref(node) as usize, id);
        }

        built
            .get(&(std::ptr::from_ref(root) as usize))
            .copied()
            .unwrap_or_else(|| {
                let origin = self.origin(root);
                self.refuse_cond(Construct::ConditionalExpression, None, [root], origin)
            })
    }

    fn build_condition(&mut self, node: &Expr, built: &HashMap<usize, CondId>) -> CondId {
        let origin = self.origin(node);
        let recall = |expr: &Expr| built.get(&(std::ptr::from_ref(expr) as usize)).copied();

        match node {
            Expr::BoolOp(boolean) => {
                let mut combined: Option<CondId> = None;
                for value in &boolean.values {
                    let Some(operand) = recall(value) else {
                        continue;
                    };
                    combined = Some(match combined {
                        None => operand,
                        Some(previous) => match boolean.op {
                            ast::BoolOp::And => self.builder.and(previous, operand, origin.clone()),
                            ast::BoolOp::Or => self.builder.or(previous, operand, origin.clone()),
                        },
                    });
                }
                combined.unwrap_or_else(|| {
                    self.refuse_cond(Construct::ConditionalExpression, None, [node], origin)
                })
            }

            Expr::UnaryOp(unary) if matches!(unary.op, ast::UnaryOp::Not) => {
                match recall(&unary.operand) {
                    Some(operand) => self.builder.not(operand, origin),
                    None => {
                        self.refuse_cond(Construct::ConditionalExpression, None, [node], origin)
                    }
                }
            }

            Expr::Compare(comparison) => self.comparison(comparison),

            // Everything else in a condition position is a truth test on a
            // value. In Python that means "not equal to zero" -- a language
            // fact, spelled out here so that Core never learns it. If the value
            // is not an integer the translation of it refuses, and the
            // comparison simply carries that refusal.
            other => {
                // Nothing reads this as a number: the comparison below is how
                // truthiness is spelled, and `landav_its::lower` answers a
                // comparison over a declared node with "either branch". So a
                // signature may be resolved here even though the nodes are kept
                // - which is what makes `if isinstance(x, int):` the shape the
                // corpus actually writes rather than a shape only a bare
                // statement gets. See [`Translator::truth_test`].
                let outer = core::mem::replace(&mut self.truth_test, true);
                let value = self.expression(other);
                self.truth_test = outer;
                let zero = self.builder.int(0, origin.clone());
                self.builder.compare(CompareOp::Ne, value, zero, origin)
            }
        }
    }

    fn comparison(&mut self, comparison: &ast::ExprCompare) -> CondId {
        let origin = self.origin(comparison);

        // Decide **before** translating an operand. `in`, `not in`, `is` and
        // `is not` are membership and identity, both of which need a model this
        // fragment does not have - and the refusal that stands in for them is a
        // fresh node that references neither side. An operand translated first
        // and then abandoned is an `Unsupported` node in the arena with nothing
        // pointing at it, which `Walk::reconciled` answers with `Unknown` for
        // the entire function rather than a region for the comparison. `LAN-90`.
        //
        // Only the *refused* operators need this. An operand of a comparison
        // that is understood stays referenced by the `compare` node below, so it
        // is reachable and gets charged where it stands.
        if let Some(refused) = comparison
            .ops
            .iter()
            .find(|candidate| compare_of(candidate).is_none())
        {
            let construct = match refused {
                ast::CmpOp::In | ast::CmpOp::NotIn => Construct::Collection,
                _ => Construct::NonIntegerValue,
            };
            return self.refuse_cond(
                construct,
                Some("membership or identity comparison"),
                compare_operands(comparison),
                origin,
            );
        }

        // `a < b < c` is one node with three operands and two operators
        // here, where the previous parser gave a `left` beside a list of
        // `comparators`. Same chain, read off one list: operand `i` against
        // operand `i + 1` under operator `i`.
        let mut left = self.expression(comparison.first_operand());
        let mut combined: Option<CondId> = None;

        for (op, right_expr) in comparison
            .ops
            .iter()
            .zip(comparison.operands.iter().skip(1))
        {
            let right = self.expression(right_expr);
            let Some(operator) = compare_of(op) else {
                // Unreachable: every operator was checked above. Kept as a
                // refusal rather than a panic - a frontend that grows an
                // operator and forgets the guard must still refuse, not abort.
                let construct = match op {
                    ast::CmpOp::In | ast::CmpOp::NotIn => Construct::Collection,
                    _ => Construct::NonIntegerValue,
                };
                return self.refuse_cond(
                    construct,
                    Some("membership or identity comparison"),
                    compare_operands(comparison),
                    origin,
                );
            };
            // `a < b < c` is `a < b and b < c`, with `b` evaluated once. Every
            // expression here is pure, so writing it twice changes nothing.
            let link = self.builder.compare(operator, left, right, origin.clone());
            combined = Some(match combined {
                None => link,
                Some(previous) => self.builder.and(previous, link, origin.clone()),
            });
            left = right;
        }

        combined.unwrap_or_else(|| {
            self.refuse_cond(
                Construct::ConditionalExpression,
                None,
                compare_operands(comparison),
                origin,
            )
        })
    }

    // -- expressions --------------------------------------------------------

    /// Translates an expression, worklist-driven.
    fn expression(&mut self, root: &Expr) -> ExprId {
        let discarding = self.discarding;
        let value_discarded = self.value_discarded;
        if value_discarded && let Some(leaf) = self.cost_only_leaf(root) {
            return leaf;
        }
        let ordered = postorder(root, |expr| {
            expression_children(
                expr,
                &self.integers,
                &self.collections,
                discarding,
                value_discarded,
            )
        });
        // `LAN-97`: a call this traversal did not reach gets no node, so it is
        // in no ledger and no bound, and a projection counting calls would
        // report a *confident* number below the truth. The program says so
        // once, here, rather than at each of the arms that can do it.
        if conceals_a_call(root, &ordered) {
            self.builder.mark_concealed_call();
        }
        let mut built: HashMap<usize, ExprId> = HashMap::new();

        for node in ordered {
            let id = self.build_expression(node, &built);
            built.insert(std::ptr::from_ref(node) as usize, id);
        }

        built
            .get(&(std::ptr::from_ref(root) as usize))
            .copied()
            .unwrap_or_else(|| {
                let origin = self.origin(root);
                self.refuse_expr(Construct::NonIntegerValue, None, root, origin)
            })
    }

    /// A root whose value nothing reads and whose evaluation is one step: a
    /// name this fragment cannot hold, or a constant that is neither an integer
    /// nor a boolean. `LAN-117`.
    ///
    /// Only the **root** qualifies, and only under
    /// [`Translator::value_discarded`]. An operand is not a root: `return -x`
    /// and `y = a + b` run an operator over values this fragment cannot type,
    /// which may be user code, so the operands keep refusing and the operator's
    /// cost stays covered. A name that *is* an integer is translated as itself;
    /// nothing is gained by hiding it.
    ///
    /// The node built is a literal `0` with no region, like the string constant
    /// in a discarded position above it: the value is wrong and nothing reads
    /// it, and the step is the enclosing statement's own.
    fn cost_only_leaf(&mut self, root: &Expr) -> Option<ExprId> {
        let leaf = match root {
            Expr::Name(name) => !self.integers.contains(name.id.as_str()),
            leaf => leaf.is_literal_expr() && !is_integral_literal(leaf),
        };
        leaf.then(|| {
            let origin = self.origin(root);
            self.builder.int(0, origin)
        })
    }

    fn build_expression(&mut self, node: &Expr, built: &HashMap<usize, ExprId>) -> ExprId {
        let origin = self.origin(node);
        let recall = |expr: &Expr| built.get(&(std::ptr::from_ref(expr) as usize)).copied();

        match node {
            Expr::NumberLiteral(number) => match &number.value {
                ast::Number::Int(value) => match value.as_i64() {
                    Some(literal) => self.builder.int(literal, origin),
                    // Python integers are unbounded; the fragment's are not.
                    // Truncating would change the program, so it refuses.
                    None => self.refuse_expr(Construct::ArithmeticOverflow, None, node, origin),
                },
                // A float or a complex is a number this fragment cannot hold.
                ast::Number::Float(_) | ast::Number::Complex { .. } => {
                    self.refuse_expr(Construct::NonIntegerValue, None, node, origin)
                }
            },
            // `True` is `1` and `False` is `0`, exactly, in Python.
            Expr::BooleanLiteral(flag) => self.builder.int(i64::from(flag.value), origin),
            // A string or a bytes literal. Evaluated for its effect it has
            // none - nothing is written and no name changes meaning - so in a
            // discarded position it is not a refusal at all. See
            // [`Translator::discarding`]. The previous parser folded a literal
            // tuple into this arm; this one gives it `Expr::Tuple`, which has
            // an arm of its own below.
            Expr::StringLiteral(_) | Expr::BytesLiteral(_) => {
                if self.discarding {
                    return self.builder.int(0, origin);
                }
                self.refuse_expr(Construct::Collection, None, node, origin)
            }
            Expr::NoneLiteral(_) | Expr::EllipsisLiteral(_) => {
                self.refuse_expr(Construct::NonIntegerValue, None, node, origin)
            }

            Expr::Name(name) => self.read(name.id.as_str(), node),

            Expr::BinOp(binary) => {
                let Some(op) = arith_of(&binary.op) else {
                    // `x ** 2` is polynomial and `x ** y` is not, so the
                    // exponent decides, and only a small literal qualifies.
                    if matches!(binary.op, ast::Operator::Pow)
                        && let Some(exponent) = literal_exponent(&binary.right)
                    {
                        return match recall(&binary.left) {
                            Some(base) => self.builder.pow(base, exponent, origin),
                            None => {
                                self.refuse_expr(Construct::NonPolynomialPower, None, node, origin)
                            }
                        };
                    }
                    // `//`, `%`, `>>` and `<<` are not polynomials, but three
                    // of them are dominated by their left operand and the
                    // fourth is a multiplication. See [`Approximated`].
                    if let Some(approximation) =
                        approximation_of(binary, &self.integers, &self.collections)
                        && let Some(left) = recall(&binary.left)
                    {
                        return match approximation {
                            Approximated::Scaled(factor) => {
                                let scale = self.builder.int(factor, origin.clone());
                                self.builder.arith(ArithOp::Mul, left, scale, origin)
                            }
                            // The refusal keeps pointing at the dividend, so
                            // the engine may read its magnitude and the ITS
                            // still refuses to build a system it cannot model.
                            Approximated::ByDividend => self.builder.unsupported_expr_bounded(
                                refusal_for(&binary.op),
                                spelling_of(&binary.op),
                                left,
                                origin,
                            ),
                        };
                    }
                    return self.refuse_expr(refusal_for(&binary.op), None, node, origin);
                };
                match (recall(&binary.left), recall(&binary.right)) {
                    (Some(left), Some(right)) => self.builder.arith(op, left, right, origin),
                    _ => self.refuse_expr(Construct::NonIntegerValue, None, node, origin),
                }
            }

            Expr::UnaryOp(unary) => match unary.op {
                ast::UnaryOp::USub => match recall(&unary.operand) {
                    Some(operand) => self.builder.neg(operand, origin),
                    None => self.refuse_expr(Construct::NonIntegerValue, None, node, origin),
                },
                ast::UnaryOp::UAdd => recall(&unary.operand).unwrap_or_else(|| {
                    self.refuse_expr(Construct::NonIntegerValue, None, node, origin)
                }),
                // `~n` is a bitwise operator whose result the fragment has no
                // rule for, and it stays refused wherever it is written. It is
                // the arm next door on purpose: `Not` and `Invert` are one
                // character apart in Python and one variant apart here, and the
                // widening below must not reach this one.
                ast::UnaryOp::Invert => {
                    self.refuse_expr(Construct::BitwiseOperator, None, node, origin)
                }
                // `not x`, in a position that reads no value from it. The
                // fourth member of the family below - see the `IfExp | BoolOp`
                // arm for the argument, which is identical and if anything
                // easier here: `not` has one operand, evaluates it exactly once
                // and never short-circuits, so charging its operand is the
                // truth rather than an upper bound. `build_condition` has
                // always handled `Not` in full, so nothing new is being taught
                // about negation; what changes is that a `return not f(n)` now
                // names `f` instead of blaming the negation.
                //
                // Value position stays refused, for the report rather than for
                // soundness: `x = not n` condemns `x` as `non-integer-value`
                // either way - `is_integer_expr` has no `Not` arm and must not
                // gain one - and "`x` is not a proven integer" without "because
                // of the negation" names a symptom and withholds the cause. See
                // [`Translator::value_discarded`].
                ast::UnaryOp::Not => {
                    if self.value_discarded {
                        return self.builder.int(0, origin);
                    }
                    self.refuse_expr(Construct::ConditionalExpression, None, node, origin)
                }
            },

            Expr::Call(call) => {
                // `len(items)` for a collection **parameter** is the one call
                // this fragment can read, because its value is a natural number
                // the caller already knows. Everything else is a region.
                if let Some(name) = length_of_collection(call, &self.collections) {
                    let length = length_var(&name);
                    self.lengths_read.insert(length.clone());
                    return self.builder.var(length, origin);
                }
                // The callee as the source spelled it, and the spelling is
                // the point. A bare `append(v)` may be matched against a
                // signature row; `x.append(v)` on a receiver whose class this
                // analysis has never seen is not the builtin and never
                // resolves (`declaration_for`, condition 2). One is actionable
                // by adding a row and the other is not, so a reader of the
                // report - or a tally over the JSON - has to be able to tell
                // them apart. Python's own documentation writes a method as
                // `.append`, and the leading dot is that distinction without a
                // second field. `LAN-108`.
                let detail = match call.func.as_ref() {
                    Expr::Name(name) => name.id.to_string(),
                    Expr::Attribute(attribute) => format!(".{}", attribute.attr),
                    _ => "call".to_owned(),
                };
                // The arguments are evaluated whether or not the callee can be
                // read, so a call among them is a call this program issues.
                // Charging them is what makes `fetch(g(n))` two regions rather
                // than one; *referencing* them is what keeps the inner one from
                // being an orphan in the position that is not hoisted through a
                // scratch builder - a condition, where `Walk::reconciled` would
                // otherwise fail the whole function closed to `Unknown`. See
                // [`landav_its::SourceExpr::Unsupported`]'s `evaluates`.
                //
                // `recall` is what keeps this in step with
                // `expression_children`, which descends into some arguments and
                // not others: only a translated argument is in `built`, so this
                // references exactly what exists and cannot name a node that was
                // never made or leave one that was.
                let evaluated: Vec<_> = call_arguments(call)
                    .into_iter()
                    .filter_map(recall)
                    .collect();
                // A callee the signature pack accounts for. `LAN-94`: the node
                // is still an `Unsupported` node - this fragment has no value
                // for a `bool` - but it is no longer a *hole*, so it costs a
                // constant and the loop below the guard keeps its trip count.
                if let Some(effect) = self.declaration_for(call) {
                    return self.builder.declared_expr(
                        Construct::Call,
                        detail,
                        evaluated,
                        effect,
                        origin,
                    );
                }
                // A callee the pack knows cannot rebind a local, at a cost it
                // cannot bound. `LAN-103`: the call stays a hole and the loop
                // below it keeps its trip count.
                let writes = self.writes_of_call(call);
                self.builder.unsupported_expr_evaluating_writing(
                    Construct::Call,
                    detail,
                    evaluated,
                    writes,
                    origin,
                )
            }
            Expr::Attribute(attribute) => self.refuse_expr(
                Construct::Attribute,
                Some(attribute.attr.as_str()),
                node,
                origin,
            ),
            Expr::Subscript(_) | Expr::Slice(_) | Expr::Starred(_) => {
                self.refuse_expr(Construct::Subscript, None, node, origin)
            }
            // A display, and the f-string that shares its shape. Building one
            // costs no source step, so in a discarded position it is free - and
            // its elements have been translated already (see
            // `expression_children`), so a call hidden inside one is named and
            // placed where it stands rather than vanishing with the container.
            Expr::List(_) | Expr::Tuple(_) | Expr::Set(_) | Expr::Dict(_) | Expr::FString(_) => {
                if self.discarding {
                    return self.builder.int(0, origin);
                }
                self.refuse_expr(Construct::Collection, None, node, origin)
            }
            // A template string (PEP 750) builds a `Template`, not a
            // `str`. Before `LAN-132` it refused as `Collection`, which named
            // it a string value and was wrong about the program;
            // [`Construct::TemplateString`] carries the reasoning. The
            // interpolations are still walked, so the region still gets its
            // interior named.
            Expr::TString(_) => {
                if self.discarding {
                    return self.builder.int(0, origin);
                }
                self.refuse_expr(Construct::TemplateString, None, node, origin)
            }
            // Jupyter magic. Unreachable from a `.py` file parsed as a
            // module; refused rather than dropped, for the reason this file's
            // documentation gives about every match ending in a refusal.
            Expr::IpyEscapeCommand(_) => self.refuse_expr(Construct::Call, None, node, origin),
            Expr::ListComp(_) | Expr::SetComp(_) | Expr::DictComp(_) | Expr::Generator(_) => {
                self.refuse_expr(Construct::Comprehension, None, node, origin)
            }
            Expr::Lambda(_) => self.refuse_expr(Construct::Declaration, None, node, origin),
            Expr::Await(_) | Expr::Yield(_) | Expr::YieldFrom(_) => {
                self.refuse_expr(Construct::Coroutine, None, node, origin)
            }
            Expr::Named(_) => self.refuse_expr(Construct::BindingForm, None, node, origin),
            // A ternary and an `and`/`or` chain, in a position that reads no
            // value from them. Neither costs a source step of its own and
            // neither can bind anything, so what is left is their operands -
            // already translated by `expression_children`, so a call inside one
            // is named where it stands instead of vanishing with the container.
            //
            // Charging **every** operand is an upper bound rather than the
            // truth, because `and` may skip its right-hand side and a ternary
            // runs one arm of two. Everything the operands contribute here is a
            // refusal, so the over-charge can only ever be a hole that denotes
            // `omega` too many - never a false `Theta`, since a function with a
            // hole is `Partial` and `exact_elsewhere` speaks only for the
            // arithmetic outside the holes, which is untouched.
            //
            // In value position all three stay refused; see
            // [`Translator::value_discarded`].
            Expr::If(_) | Expr::BoolOp(_) => {
                if self.value_discarded {
                    return self.builder.int(0, origin);
                }
                self.refuse_expr(Construct::ConditionalExpression, None, node, origin)
            }
            // A comparison, with the same argument and one exception. `in`,
            // `not in`, `is` and `is not` are refused whatever position they
            // stand in: `x in items` runs `__contains__`, which is arbitrary
            // user code with an arbitrary cost, exactly as `x.y` runs a
            // `property`. `comparison` already refuses them under these names
            // in condition position, and one operator answers to one construct
            // wherever it is written.
            Expr::Compare(comparison) => {
                if self.value_discarded {
                    let Some(refused) = membership_or_identity(comparison) else {
                        return self.builder.int(0, origin);
                    };
                    return self.refuse_expr(
                        refused,
                        Some("membership or identity comparison"),
                        node,
                        origin,
                    );
                }
                self.refuse_expr(Construct::ConditionalExpression, None, node, origin)
            }
        }
    }

    /// Reads a variable, or refuses if it is not a proven integer.
    fn read<T: Ranged>(&mut self, name: &str, node: &T) -> ExprId {
        let origin = self.origin(node);
        if self.integers.contains(name) {
            return self.builder.var(VarName::new(name), origin);
        }
        // A name read has no interior and no effect: it is a value this
        // fragment cannot hold, and nothing else. `LAN-100`.
        self.builder.unsupported_expr_writing(
            Construct::NonIntegerValue,
            Some(Symbol::from(name)),
            Writes::nothing(),
            origin,
        )
    }
}

/// Whether evaluating `expr` is a bare name lookup, or a tuple of them.
///
/// # Why these are the expressions worth *not* translating
///
/// `except ValueError:`, `except (ValueError, TypeError):` and
/// `raise StopIteration` name a class and nothing more. The lookup runs no user
/// code, costs no source step, and its value is never bound to anything this
/// analysis reads - so there is nothing to charge and nothing to refuse.
///
/// [`Translator::read`] would refuse each name as `non-integer-value` all the
/// same, because it answers the *value* question and the value is what is not
/// wanted here. That refusal is a named hole in the report, so translating
/// these would put a spurious hole on nearly every `try` in the corpus and tell
/// the user to go and look at the word `ValueError`.
///
/// Anything else is translated as usual. `except self.errors:` runs a
/// `property`; `raise ValueError(explain(n))` runs a call. Both have unknown
/// costs and both must be named where they stand.
/// Whether a decorator makes a method's first parameter not an instance.
/// `LAN-120`.
fn is_static_or_class(decorator: &ast::Decorator) -> bool {
    decorator_names_a_binding(&decorator.expression)
}

/// The decorator's own expression, asked the same question.
fn decorator_names_a_binding(decorator: &Expr) -> bool {
    let name = match decorator {
        Expr::Name(name) => name.id.as_str(),
        Expr::Attribute(attribute) => attribute.attr.as_str(),
        Expr::Call(call) => return decorator_names_a_binding(&call.func),
        _ => return true,
    };
    matches!(name, "staticmethod" | "classmethod")
}

fn is_name_lookup(expr: &Expr) -> bool {
    match expr {
        Expr::Name(_) => true,
        Expr::Tuple(tuple) => tuple.elts.iter().all(is_name_lookup),
        _ => false,
    }
}

/// A `range` step that keeps the loop in the fragment.
fn literal_step(expr: &Expr) -> Option<i64> {
    match expr {
        literal if is_integral_literal(literal) => integer_value(literal),
        Expr::UnaryOp(unary) if matches!(unary.op, ast::UnaryOp::USub) => {
            literal_step(&unary.operand)?.checked_neg()
        }
        _ => None,
    }
}

/// The fragment's comparison for a Python one, if it has one.
const fn compare_of(op: &ast::CmpOp) -> Option<CompareOp> {
    match op {
        ast::CmpOp::Lt => Some(CompareOp::Lt),
        ast::CmpOp::LtE => Some(CompareOp::Le),
        ast::CmpOp::Gt => Some(CompareOp::Gt),
        ast::CmpOp::GtE => Some(CompareOp::Ge),
        ast::CmpOp::Eq => Some(CompareOp::Eq),
        ast::CmpOp::NotEq => Some(CompareOp::Ne),
        ast::CmpOp::In | ast::CmpOp::NotIn | ast::CmpOp::Is | ast::CmpOp::IsNot => None,
    }
}

/// The construct a comparison refuses under, if any of its operators is
/// membership or identity.
///
/// `None` means every operator is one the fragment understands. Deliberately a
/// free function rather than a method on `Translator::comparison`, which makes
/// the same decision for a **condition**: the two positions build different
/// kinds of node, and the one thing they must agree on is which operators are
/// refused and under what name.
fn membership_or_identity(comparison: &ast::ExprCompare) -> Option<Construct> {
    comparison
        .ops
        .iter()
        .find(|candidate| compare_of(candidate).is_none())
        .map(|refused| match refused {
            ast::CmpOp::In | ast::CmpOp::NotIn => Construct::Collection,
            _ => Construct::NonIntegerValue,
        })
}

/// The children of an expression that the fragment translates.
///
/// Almost only the forms that survive into the fragment have children here. A
/// refused form has none, because it becomes one `Unsupported` node whose
/// interior is never inspected -- which is what keeps a refused comprehension
/// from producing a refusal per node inside it.
///
/// The one exception is a refused **call**, whose arguments are evaluated
/// before it whatever the callee turns out to be. It is an exception because
/// the call's node *references* what is translated under it, so nothing is
/// orphaned; see the arm below for what is descended into and what is not.
fn expression_children<'e>(
    expr: &'e Expr,
    candidates: &BTreeSet<String>,
    collections: &BTreeSet<String>,
    discarding: bool,
    value_discarded: bool,
) -> Vec<&'e Expr> {
    // A refused call's arguments. The call itself stays refused in every
    // position - nothing here widens the fragment - but its arguments are
    // evaluated before it whatever it turns out to be, so a call written among
    // them is a call this program issues and has to be named where it stands.
    // Leaving them untranslated is how `fetch(g(n))` came to be byte-for-byte
    // the report of `fetch(n)`: `g` was in no arena, no ledger and no bound,
    // and `Walk::reconciled` cannot notice a node that was never built.
    //
    // This is the only arm whose parent is a *refused* form, and it is sound
    // only because `build_expression`'s `Expr::Call` arm points the refusal at
    // whatever this returns, through `SourceExpr::Unsupported`'s `evaluates`.
    // Translating without referencing leaves the orphan `LAN-90` closed;
    // referencing without translating leaves a dangling identifier.
    //
    // # Why only the arguments that reach a call
    //
    // Because an argument's **value** is read by nothing here - the call's own
    // node stands for the result - and its **cost** is the only question left.
    // A name lookup and a literal cost nothing, so translating them buys no
    // region and volunteers an answer to the question nobody asked: measured
    // over `/usr/lib/python3.12`, descending into every argument moves 488
    // functions out of "blocked solely by a call", 440 of them onto
    // `non-integer-value` for an argument whose value is never read. Naming a
    // construct that is not the obstacle sends the reader to the wrong line,
    // which is the same argument `negated_expressions.rs` makes.
    //
    // An argument that reaches an *attribute* or a *subscript* is a real cost
    // this still does not name - `x.y` runs a `property` - and that is a
    // deliberate omission with a measurement attached (148 and 31 functions),
    // not an oversight: the enclosing call's region denotes `omega` and
    // dominates it exactly as it did before, so nothing here is unsound. It is
    // a separate widening, to be argued for and measured on its own.
    if let Expr::Call(call) = expr
        && length_of_collection(call, collections).is_none()
    {
        return call_arguments(call)
            .into_iter()
            .filter(|argument| {
                reaches_a_call(
                    argument,
                    candidates,
                    collections,
                    discarding,
                    value_discarded,
                ) || (!costs_nothing(argument)
                    && placeable_without_value_read(argument, collections))
            })
            .collect();
    }
    translated_children(expr, candidates, collections, discarding, value_discarded)
}

/// The expressions a call evaluates before the call itself.
///
/// Positional and keyword arguments alike: `fetch(key=g(n))` runs `g` exactly
/// as `fetch(g(n))` does, and the two live in different lists in the AST.
///
/// Deliberately **not** the callee. `inspect.ismodule(x)` evaluates
/// `inspect.ismodule` - an attribute access, which runs a `property` and so
/// costs something - and naming that is a real improvement, but it is a
/// separate widening with its own measurement: it renames functions the corpus
/// counts as blocked by a call, and this change is not the place to do that
/// quietly.
fn call_arguments(call: &ast::ExprCall) -> Vec<&Expr> {
    call.arguments
        .args
        .iter()
        .chain(call.arguments.keywords.iter().map(|keyword| &keyword.value))
        .collect()
}

/// What evaluating expressions this fragment did **not** translate may change
/// in the frame they stand in.
///
/// `LAN-100`. A refused expression becomes one `Unsupported` node whose
/// interior is never inspected - which is what keeps a refused comprehension
/// from producing a refusal per node inside it - so the interior has to be
/// scanned *here*, once, for the two things that decide what the engine may
/// keep reading across the node:
///
/// * a **call**, a **walrus**, an `await` or a `yield` may rebind a local of
///   this frame - a call through a closure over it, a walrus directly - and
///   the answer is the widest one, [`Writes::frame`]. It outranks the
///   construct: `x[(n := 5)]` is a subscript, and a subscript's own answer is
///   "nothing";
/// * anything else runs at most user code in **its own** frame - a `property`,
///   a `__getitem__`, an `__add__` on two objects - which cannot rebind a name
///   here but may mutate an object, so a length read on entry is gone:
///   [`Writes::at_most`] of no names;
/// * a name, a literal, and a tuple or list of those do nothing at all:
///   [`Writes::nothing`].
///
/// A lambda's body runs later, in its own frame, and is not scanned; its
/// defaults are evaluated now and are. A comprehension's walrus binds in the
/// *enclosing* scope, which is exactly why the scan does descend into one.
fn effect_of_untranslated<'e>(roots: impl IntoIterator<Item = &'e Expr>) -> Writes {
    let mut pure = true;
    let mut work: Vec<&Expr> = roots.into_iter().collect();
    while let Some(node) = work.pop() {
        match node {
            Expr::Call(_)
            | Expr::Named(_)
            | Expr::Await(_)
            | Expr::Yield(_)
            | Expr::YieldFrom(_) => return Writes::frame(),
            Expr::Name(_) => {}
            leaf if leaf.is_literal_expr() => {}
            Expr::Tuple(tuple) => work.extend(tuple.elts.iter()),
            Expr::List(list) => work.extend(list.elts.iter()),
            Expr::Lambda(lambda) => {
                pure = false;
                work.extend(lambda_defaults(lambda.parameters.as_deref()));
            }
            other => {
                pure = false;
                work.extend(interior_of(other));
            }
        }
    }
    if pure {
        Writes::nothing()
    } else {
        Writes::at_most([])
    }
}

/// Whether [`effect_of_untranslated`] finds something that may rebind a local
/// of this frame among `roots`.
fn rebinds_the_frame<'e>(roots: impl IntoIterator<Item = &'e Expr>) -> bool {
    matches!(effect_of_untranslated(roots).locals(), Locals::Any)
}

/// The operands a comparison evaluates, left to right.
fn compare_operands(comparison: &ast::ExprCompare) -> Vec<&Expr> {
    comparison.operands.iter().collect()
}

/// The default values a lambda evaluates when it is *defined*.
///
/// A lambda's parameter list is optional here (`lambda: 1` has none), and a
/// list with no parameters evaluates no defaults.
fn lambda_defaults(args: Option<&ast::Parameters>) -> Vec<&Expr> {
    args.map(|args| {
        args.posonlyargs
            .iter()
            .chain(args.args.iter())
            .chain(args.kwonlyargs.iter())
            .filter_map(|parameter| parameter.default.as_deref())
            .collect()
    })
    .unwrap_or_default()
}

/// Every direct sub-expression of `expr`, whatever its kind.
///
/// The exhaustive walk [`effect_of_untranslated`] needs, and deliberately
/// separate from [`expression_children`], which lists what the *fragment*
/// translates and must stay that way.
fn interior_of(expr: &Expr) -> Vec<&Expr> {
    match expr {
        Expr::BoolOp(boolean) => boolean.values.iter().collect(),
        Expr::Named(named) => vec![named.target.as_ref(), named.value.as_ref()],
        Expr::BinOp(binary) => vec![binary.left.as_ref(), binary.right.as_ref()],
        Expr::UnaryOp(unary) => vec![unary.operand.as_ref()],
        Expr::Lambda(lambda) => lambda_defaults(lambda.parameters.as_deref()),
        Expr::If(ternary) => vec![
            ternary.test.as_ref(),
            ternary.body.as_ref(),
            ternary.orelse.as_ref(),
        ],
        Expr::Dict(dict) => dict
            .items
            .iter()
            .flat_map(|item| item.key.iter().chain(core::iter::once(&item.value)))
            .collect(),
        Expr::Set(set) => set.elts.iter().collect(),
        Expr::ListComp(comprehension) => core::iter::once(comprehension.elt.as_ref())
            .chain(generator_parts(&comprehension.generators))
            .collect(),
        Expr::SetComp(comprehension) => core::iter::once(comprehension.elt.as_ref())
            .chain(generator_parts(&comprehension.generators))
            .collect(),
        Expr::Generator(comprehension) => core::iter::once(comprehension.elt.as_ref())
            .chain(generator_parts(&comprehension.generators))
            .collect(),
        // The key is optional: `{**d for d in dicts}` (PEP 798) has a value
        // and no key. The comprehension is refused whichever shape it is, so
        // this only decides which sub-expressions a walk reaches.
        Expr::DictComp(comprehension) => comprehension
            .key
            .as_deref()
            .into_iter()
            .chain(core::iter::once(&*comprehension.value))
            .chain(generator_parts(&comprehension.generators))
            .collect(),
        Expr::Await(awaited) => vec![awaited.value.as_ref()],
        Expr::Yield(yielded) => yielded.value.as_deref().into_iter().collect(),
        Expr::YieldFrom(yielded) => vec![yielded.value.as_ref()],
        Expr::Compare(comparison) => compare_operands(comparison),
        Expr::Call(call) => core::iter::once(call.func.as_ref())
            .chain(call_arguments(call))
            .collect(),
        Expr::FString(joined) => crate::syntax::fstring_expressions(joined),
        // Refused as a value, scanned all the same: a call or a walrus inside
        // `t"{...}"` is work this program does. See `tstring_expressions`.
        Expr::TString(template) => crate::syntax::tstring_expressions(template),
        Expr::IpyEscapeCommand(_) => Vec::new(),
        // Spelled out rather than asked with `is_literal_expr`, because this
        // match has no catch-all: a guard satisfies no exhaustiveness check,
        // and a literal kind added to the parser must break this build rather
        // than slip through unwalked.
        Expr::StringLiteral(_)
        | Expr::BytesLiteral(_)
        | Expr::NumberLiteral(_)
        | Expr::BooleanLiteral(_)
        | Expr::NoneLiteral(_)
        | Expr::EllipsisLiteral(_)
        | Expr::Name(_) => Vec::new(),
        Expr::Attribute(attribute) => vec![attribute.value.as_ref()],
        Expr::Subscript(subscript) => vec![subscript.value.as_ref(), subscript.slice.as_ref()],
        Expr::Starred(starred) => vec![starred.value.as_ref()],
        Expr::List(list) => list.elts.iter().collect(),
        Expr::Tuple(tuple) => tuple.elts.iter().collect(),
        Expr::Slice(slice) => [
            slice.lower.as_deref(),
            slice.upper.as_deref(),
            slice.step.as_deref(),
        ]
        .into_iter()
        .flatten()
        .collect(),
    }
}

/// The expressions a comprehension's `for` clauses evaluate: each target,
/// iterable and filter.
fn generator_parts(generators: &[ast::Comprehension]) -> impl Iterator<Item = &Expr> {
    generators.iter().flat_map(|clause| {
        [&clause.target, &clause.iter]
            .into_iter()
            .chain(clause.ifs.iter())
    })
}

/// Whether a call inside `root` is one the traversal that translated it never
/// reached, and which therefore has no node in the program.
///
/// # Why this is asked centrally rather than at each refusal
///
/// [`expression_children`] descends into what the *fragment* translates, and a
/// refused form is deliberately one node whose interior is left alone - that is
/// what keeps a refused comprehension from producing a refusal per node inside
/// it, and it is sound for a **cost**, because the enclosing region denotes
/// `omega` and dominates whatever is inside.
///
/// It is not sound for a **count of calls**, and `LAN-96` closed the largest
/// case by translating a refused call's arguments where one of them reaches a
/// call. What was left is a list of containers - a callee, a refused binary
/// operator's operands, a subscript index - each its own widening with its own
/// blame cost, and a count that was wrong in the meantime. Asking the question
/// here answers it for every container at once, including the ones nobody has
/// enumerated yet: whatever the traversal did not reach, it says so.
///
/// # What counts as reached
///
/// Node identity, not shape. A call the traversal visited has something in the
/// arena standing for it - a `call` region, a declared node, or the variable
/// `len(items)` becomes - and is accounted for. Anything else is not.
///
/// A **lambda body** is deliberately not walked: [`interior_of`] yields a
/// lambda's defaults, which are evaluated where it is written, and not its
/// body, which runs when it is called. A call there is not one this statement
/// issues.
fn conceals_a_call(root: &Expr, translated: &[&Expr]) -> bool {
    let reached: BTreeSet<usize> = translated
        .iter()
        .map(|node| std::ptr::from_ref(*node) as usize)
        .collect();
    let mut work = vec![root];
    while let Some(node) = work.pop() {
        if matches!(node, Expr::Call(_)) && !reached.contains(&(std::ptr::from_ref(node) as usize))
        {
            return true;
        }
        work.extend(interior_of(node));
    }
    false
}
/// Whether evaluating `expr` costs nothing at all.
///
/// A name lookup and a literal are free, and a display of free things is free -
/// building one costs no source step, which is the same judgement
/// `build_expression` already makes for a display in a discarded position.
///
/// Deliberately a short whitelist rather than a blacklist. An attribute runs a
/// `property`, a subscript runs a `__getitem__`, a comprehension runs a loop, an
/// f-string runs `__format__`, and `a + b` on two lists runs `__add__`: the set
/// of Python expressions that genuinely cost nothing is small, and guessing
/// wrong in the other direction publishes a bound the program exceeds. See
/// [`Translator::arguments_are_accounted`], its only caller.
/// Whether `argument` is an attribute or a subscript built over names,
/// constants, `len()` reads and further attributes or subscripts - a construct
/// the fragment places as its own region, referencing nothing, so building it
/// charges exactly one node and no more.
///
/// The widening [`expression_children`] names and defers: `LAN-114`, the 148
/// attribute and 31 subscript functions it records. A declared call may close
/// over such an argument because `self.klass` becomes one `attribute` region
/// and `types[i]` one `subscript` region - each a hole denoting the property or
/// `__getitem__` the call's own region denoted `omega` over before - so naming
/// it is never an under-approximation, and the call stops erasing the frame
/// (`LAN-103`) while that cost stays named where it stands.
///
/// Scope is attribute and subscript on purpose. A display or a format string
/// descends into its *elements* (see [`translated_children`]), so declaring a
/// call over `(int, self.kind)` or `f"{t}"` would value-read the bare names
/// among them and refuse each as a `non-integer-value` nobody asked about - the
/// same noise `expression_children` records at 440 functions. Those shapes are
/// a separate change to how a display charges its interior, measured on their
/// own. A bare *call* is likewise not here: it is the obstacle
/// [`reaches_a_call`] already makes a region, and routing it through this
/// predicate would reference it twice. A `len()` over a collection parameter is
/// the one call the fragment reads as a variable, so it is a leaf.
fn placeable_without_value_read(argument: &Expr, collections: &BTreeSet<String>) -> bool {
    // Only an attribute or a subscript roots a placeable argument; a bare name,
    // a constant or a `len()` already costs nothing and must not be descended
    // into, because building a name reads its value.
    if !matches!(argument, Expr::Attribute(_) | Expr::Subscript(_)) {
        return false;
    }
    let mut work = vec![argument];
    while let Some(node) = work.pop() {
        match node {
            Expr::Name(_) => {}
            leaf if leaf.is_literal_expr() => {}
            Expr::Attribute(attribute) => work.push(attribute.value.as_ref()),
            Expr::Subscript(subscript) => {
                work.push(subscript.value.as_ref());
                work.push(subscript.slice.as_ref());
            }
            // The one call that is a variable read, not a region.
            Expr::Call(call) if length_of_collection(call, collections).is_some() => {}
            _ => return false,
        }
    }
    true
}

/// Whether `expr` is a format string whose cost is constant: an f-string or a
/// `%` format over names, constants and `len()` reads.
///
/// `LAN-115`. Building such a string is bounded by the format's own length,
/// which is a constant of the program, so it costs exactly what the string
/// literal `ValueError("bad")` costs - nothing this fragment's variables can
/// see. Treated as [`costs_nothing`] is at the call sites that consult it: the
/// enclosing constructor declares over it, and because it is never descended
/// into (it is not `costs_nothing` by type, but it is accounted the same way),
/// its interpolations are never value-read.
///
/// An interpolation must itself cost nothing - a name, a constant, a `len()`,
/// or a display of those. A call (`f"{g()}"`) or any value-read construct
/// (`f"{a + b}"`, `f"{self.x}"`) makes the whole format *not* constant, so the
/// enclosing call keeps its hole and the `omega` that cover charges stays over
/// the interpolation's real cost. Treating a bare name read as free is the
/// trust the fragment already extends everywhere; an attribute or a call is
/// not, so it is excluded rather than silently freed.
fn format_is_constant(expr: &Expr) -> bool {
    match expr {
        // Every interpolation of an f-string, including the ones inside a
        // nested format spec, must cost nothing. The literal runs between
        // them are not expressions at all here and cost nothing by
        // construction - so the two mutually recursive arms the previous
        // parser needed, a `JoinedStr` of `FormattedValue`s each recursing on
        // its own spec, are exactly the walk `fstring_expressions` does.
        Expr::FString(joined) => crate::syntax::fstring_expressions(joined)
            .into_iter()
            .all(costs_nothing),
        // A plain `"..."` or `b"..."`. Not an integer, so not something whose
        // value is read.
        Expr::StringLiteral(_) | Expr::BytesLiteral(_) => true,
        // A t-string is **not** one of these, and says so here rather than
        // falling into the catch-all, because this is the one place somebody
        // extending PEP 750 support would reach for. `f"..."` is free here
        // because the `str` it builds is bounded by the format literal;
        // `t"..."` builds a `Template` that user-written code consumes
        // afterwards, so the bound does not follow. See
        // [`Construct::TemplateString`].
        Expr::TString(_) => false,
        // `"fmt" % args` - `%` formatting, distinguished from integer modulo by
        // a string literal on the left. The right is the interpolated values,
        // which must cost nothing; a tuple of names (`"%s %s" % (a, b)`) is
        // `costs_nothing`. Integer `a % b` has a `Name` left and is untouched.
        Expr::BinOp(binary)
            if matches!(binary.op, ast::Operator::Mod)
                && matches!(
                    binary.left.as_ref(),
                    Expr::StringLiteral(_) | Expr::BytesLiteral(_)
                ) =>
        {
            costs_nothing(&binary.right)
        }
        _ => false,
    }
}

/// Whether `expr` is a leaf whose evaluation is one step and whose value this
/// fragment cannot hold: a name outside `candidates`, or a constant that is
/// neither an integer nor a boolean. `LAN-118`.
///
/// The free-function twin of `Translator::cost_only_leaf`, for the traversal:
/// a parent that is itself the region - a display, an f-string, a ternary arm
/// under a discarded value - has no use for such a child, and yielding it only
/// produces a `non-integer-value` refusal for a construct that is not the
/// obstacle. An integer name is *not* a cost-only leaf here, for the same
/// reason as there: translated, it is a variable the parent may reference.
fn is_cost_only_leaf(expr: &Expr, candidates: &BTreeSet<String>) -> bool {
    match expr {
        Expr::Name(name) => !candidates.contains(name.id.as_str()),
        leaf => leaf.is_literal_expr() && !is_integral_literal(leaf),
    }
}

fn costs_nothing(expr: &Expr) -> bool {
    let mut work = vec![expr];
    while let Some(node) = work.pop() {
        match node {
            Expr::Name(_) => {}
            leaf if leaf.is_literal_expr() => {}
            Expr::Tuple(tuple) => work.extend(tuple.elts.iter()),
            Expr::List(list) => work.extend(list.elts.iter()),
            _ => return false,
        }
    }
    true
}

/// Whether translating `root` would produce at least one `call` region.
///
/// The filter on [`expression_children`]'s call arm, and it is written against
/// [`translated_children`] rather than against [`expression_children`] for two
/// reasons. It answers exactly the question asked - *this* traversal reaches a
/// call, so `table[g(n)]` is `false` because the subscript has no children and
/// the descent would stop there having named a subscript and no call - and it
/// terminates without recursion, which matters: expression depth is capped at
/// ten thousand, and a version of this that recursed through the call arm would
/// nest one stack frame per `f(f(f(...)))` and abort.
///
/// The one call the fragment accepts, `len(items)` over a collection
/// parameter, is not a call region: it becomes a variable read.
fn reaches_a_call(
    root: &Expr,
    candidates: &BTreeSet<String>,
    collections: &BTreeSet<String>,
    discarding: bool,
    value_discarded: bool,
) -> bool {
    let mut work = vec![root];
    while let Some(node) = work.pop() {
        if let Expr::Call(call) = node
            && length_of_collection(call, collections).is_none()
        {
            return true;
        }
        work.extend(translated_children(
            node,
            candidates,
            collections,
            discarding,
            value_discarded,
        ));
    }
    false
}

/// The children of an expression that survive into the fragment, ignoring the
/// arguments of a refused call. See [`expression_children`], its only caller
/// besides [`reaches_a_call`].
fn translated_children<'e>(
    expr: &'e Expr,
    candidates: &BTreeSet<String>,
    collections: &BTreeSet<String>,
    discarding: bool,
    value_discarded: bool,
) -> Vec<&'e Expr> {
    // The operands of a boolean, a comparison or a ternary, where the value of
    // the whole is read by nothing and `build_expression` therefore accepts it.
    // This arm is not optional precision: accepting a container while leaving
    // its interior untranslated is how a call disappears from a program with no
    // hole anywhere, and `Walk::reconciled` cannot catch it because a node that
    // was never built is not in the arena to reconcile. `return f(n) or g(n)`
    // must produce two `call` regions, and it is this that produces them.
    //
    // A comparison that `membership_or_identity` refuses gets none, in step
    // with every other refused form: its `Unsupported` node references nothing,
    // so a refusal among its operands would be an orphan (`LAN-90`).
    if value_discarded {
        let operands: Option<Vec<&'e Expr>> = match expr {
            Expr::BoolOp(boolean) => Some(boolean.values.iter().collect()),
            // The arms are value-only (`LAN-118`): a bare name or a non-integer
            // constant in one is a step the enclosing statement already pays,
            // so it is not yielded and never refused. The test is an operand -
            // `x if cond else y` reads `cond`'s truth - and is always yielded.
            Expr::If(ternary) => Some(
                core::iter::once(ternary.test.as_ref())
                    .chain(
                        [ternary.body.as_ref(), ternary.orelse.as_ref()]
                            .into_iter()
                            .filter(|arm| !is_cost_only_leaf(arm, candidates)),
                    )
                    .collect(),
            ),
            Expr::Compare(comparison) if membership_or_identity(comparison).is_none() => {
                Some(comparison.operands.iter().collect())
            }
            // The operand of a negation, for the same reason and under the same
            // obligation: `build_expression` accepts `not` here, so `return not
            // f(n)` would publish a complete bound that omits a call unless the
            // operand is translated in the same change. `~n` is deliberately
            // absent - it stays a `bitwise-operator` region, and a region's
            // interior is not translated.
            Expr::UnaryOp(unary) if matches!(unary.op, ast::UnaryOp::Not) => {
                Some(vec![unary.operand.as_ref()])
            }
            _ => None,
        };
        if let Some(operands) = operands {
            return operands;
        }
    }
    // A display's elements, and only where the display itself is not going to
    // become a refusal. In a **value** position the container refuses and
    // references nothing, so translating its elements would leave every refusal
    // among them pointing at nothing - the orphan shape `LAN-90` fixed. In a
    // **discarded** position the container is free, so the elements are the only
    // thing left that can refuse, and not translating them would publish a
    // complete bound for a function that calls something. Of the 23 stdlib
    // functions blocked solely by `collection`, 22 hide a call, an attribute or
    // a subscript inside the display.
    //
    // An element that is a bare name this fragment cannot hold, or a constant
    // that is neither an integer nor a boolean, is not yielded (`LAN-118`). The display is the
    // consumer of its value and the display is free here; the element costs
    // nothing of its own; and yielding it only to refuse it as
    // `non-integer-value` named a construct that was never the obstacle. On
    // the standard library that was 1,938 holes on `return (x, y)` and its
    // kin, and 291 on `f"{x}"`. An element with an interior - a call, an
    // attribute, an operator - is yielded as before, so `(f(n), x)` still
    // names `f`.
    if discarding {
        let elements: Option<Vec<&'e Expr>> = match expr {
            Expr::List(list) => Some(list.elts.iter().collect()),
            Expr::Tuple(tuple) => Some(tuple.elts.iter().collect()),
            Expr::Set(set) => Some(set.elts.iter().collect()),
            Expr::Dict(dict) => Some(
                dict.items
                    .iter()
                    .filter_map(|item| item.key.as_ref())
                    .chain(dict.items.iter().map(|item| &item.value))
                    .collect(),
            ),
            Expr::FString(joined) => Some(crate::syntax::fstring_expressions(joined)),
            _ => None,
        };
        if let Some(elements) = elements {
            return elements
                .into_iter()
                .filter(|element| !is_cost_only_leaf(element, candidates))
                .collect();
        }
    }
    match expr {
        Expr::BinOp(binary) => match binary.op {
            ast::Operator::Add | ast::Operator::Sub | ast::Operator::Mult => {
                vec![&binary.left, &binary.right]
            }
            // Only the base: the exponent must be a literal, read directly.
            ast::Operator::Pow => vec![&binary.left],
            // An approximated operator keeps its **left** operand: the node
            // built for it references that operand, so it must exist. The right
            // one is deliberately absent - `approximation_of` has already proved
            // it a plain integer expression, so nothing that could cost or
            // assign anything is being dropped. Adding an arm here whenever
            // `build_expression` gains one is not optional: a form with no
            // children has its interior left untranslated, and a container that
            // is *accepted* while its interior vanishes publishes a complete
            // bound that omits whatever was inside.
            ast::Operator::FloorDiv
            | ast::Operator::Mod
            | ast::Operator::LShift
            | ast::Operator::RShift => {
                if approximation_of(binary, candidates, collections).is_some() {
                    vec![&binary.left]
                } else {
                    Vec::new()
                }
            }
            _ => Vec::new(),
        },
        Expr::UnaryOp(unary) => match unary.op {
            ast::UnaryOp::USub | ast::UnaryOp::UAdd => vec![&unary.operand],
            _ => Vec::new(),
        },
        _ => Vec::new(),
    }
}

/// The sub-*conditions* of a condition.
fn condition_children(expr: &Expr) -> Vec<&Expr> {
    match expr {
        Expr::BoolOp(boolean) => boolean.values.iter().collect(),
        Expr::UnaryOp(unary) if matches!(unary.op, ast::UnaryOp::Not) => vec![&unary.operand],
        _ => Vec::new(),
    }
}

/// Every node reachable from `root`, children before parents.
///
/// Explicitly worklist-driven. Expression depth is capped at
/// `MAX_EXPRESSION_DEPTH`, which is ten thousand operators -- deep enough that
/// a recursive translation of a generated file risks the stack, and a stack
/// overflow is an abort that no lint can see.
fn postorder<'e>(root: &'e Expr, children: impl Fn(&'e Expr) -> Vec<&'e Expr>) -> Vec<&'e Expr> {
    let mut ordered = Vec::new();
    let mut work = vec![root];
    while let Some(node) = work.pop() {
        ordered.push(node);
        work.extend(children(node));
    }
    // Reversing a parents-then-children order yields children before parents,
    // so every child's identifier is in the map before its parent is built.
    ordered.reverse();
    ordered
}

/// The position of a node, as [`Location`].
fn position<T: Ranged>(path: &Path, index: &LineIndex, node: &T) -> Location {
    let (line, column) = index.position(node.start().to_usize());
    Location::new(path.to_path_buf(), line, column)
}

/// The position of a node, as an opaque [`Origin`] for Core.
fn origin_of<T: Ranged>(path: &Path, index: &LineIndex, node: &T) -> Origin {
    let (line, column) = index.position(node.start().to_usize());
    Origin::new(format!("{}:{line}:{column}", path.display()))
}

/// The position **just past** a node.
///
/// One caller: the implicit `__exit__` of a `with`, which runs after the last
/// statement of the block rather than at the `with` line. Two holes at one
/// position would also be indistinguishable to a consumer joining a hole to the
/// refusal that carries its specifics - that join is on position and construct -
/// so `__exit__` would be reported as `__enter__`.
fn origin_past<T: Ranged>(path: &Path, index: &LineIndex, node: &T) -> Origin {
    let (line, column) = index.position(node.end().to_usize());
    Origin::new(format!("{}:{line}:{column}", path.display()))
}
