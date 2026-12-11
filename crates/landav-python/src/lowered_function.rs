//! [`LoweredFunction`] - one Python function, translated into the numeric
//! fragment.

use landav_its::SourceProgram;

use crate::{body::Body, cost_declaration::CostDeclaration};

use crate::location::Location;

/// One `def`, translated into the language-neutral numeric fragment.
///
/// Holding the [`SourceProgram`] rather than an
/// [`landav_its::Its`] is deliberate. Translation and lowering are different
/// steps that fail differently: translation fails only if the *file* cannot be
/// read, whereas lowering fails whenever the function uses something outside
/// the fragment. Fusing them would make "this file has a syntax error" and
/// "this function calls `sorted`" the same kind of failure, and they need
/// different responses.
///
/// So this crate answers "what does this Python function look like in the
/// numeric fragment", and [`landav_its::lower`] answers "can that be turned
/// into a transition system". A caller runs the second on the first.
#[derive(Debug, Clone)]
pub struct LoweredFunction {
    name: String,
    class: Option<String>,
    location: Location,
    program: SourceProgram,
    /// The parameters as the source lists them, in order, receiver first for
    /// a method. Not the bound variables - those are [`SourceProgram::params`]
    /// and are named `len(items)` for a collection. `LAN-116` maps a sibling
    /// call's positional arguments onto these.
    parameters: Vec<String>,
    /// Whether another class in the same module subclasses this one and
    /// redefines this method. `LAN-116`: such a method is never composed at a
    /// call site, because the call may reach the override.
    overridden_in_module: bool,
    /// Fields of `self` whose method calls this bound priced, because the
    /// enclosing class only ever stores one kind of builtin collection into
    /// them. `LAN-127`.
    ///
    /// Carried on the function rather than read back off the program because
    /// the node has nowhere to put it: a call's `detail` is the method
    /// spelling and there is one of it. The driver pairs these with
    /// [`Self::class`] to publish the `same-class-field` premise, which is
    /// what says out loud that nothing outside the class stores anything else.
    collection_fields: Vec<String>,
    /// The `@cost` declaration this function carries, if any. `LAN-9`.
    ///
    /// Carried here rather than resolved at the call site because a
    /// declaration is a property of the source, and this is the type that says
    /// what the source held. Whether it is *honoured* is a question for the
    /// driver, which is the only place that has the derived bound to compare
    /// it against.
    declared: Option<CostDeclaration>,
    /// What the body holds after its docstring. `LAN-136`.
    ///
    /// A fact about the source, carried for the same reason [`Self::declared`]
    /// is: the driver counts it, and this is the type that says what the
    /// source held. Defaults to [`Body::Statements`], the reading that can
    /// never make a stub count look larger than it is.
    body: Body,
}

impl LoweredFunction {
    /// Pairs a name and position with the translated program.
    #[must_use]
    pub const fn new(
        name: String,
        class: Option<String>,
        location: Location,
        program: SourceProgram,
        parameters: Vec<String>,
        overridden_in_module: bool,
        collection_fields: Vec<String>,
    ) -> Self {
        Self {
            name,
            class,
            location,
            program,
            parameters,
            overridden_in_module,
            collection_fields,
            declared: None,
            body: Body::Statements,
        }
    }

    /// Attaches a `@cost` declaration. `LAN-9`.
    ///
    /// A separate step rather than an eighth constructor parameter: a
    /// declaration is not part of what identifies a lowered function, and
    /// `new` was already at the point where one more positional `Option`
    /// would be read wrong at the call site before it was read at all.
    #[must_use]
    pub fn with_declaration(mut self, declared: Option<CostDeclaration>) -> Self {
        self.declared = declared;
        self
    }

    /// Records what the body holds. `LAN-136`.
    #[must_use]
    pub const fn with_body(mut self, body: Body) -> Self {
        self.body = body;
        self
    }

    /// What the body holds after its docstring. `LAN-136`.
    #[must_use]
    pub const fn body(&self) -> Body {
        self.body
    }

    /// The `@cost` declaration this function carries. `LAN-9`.
    #[must_use]
    pub const fn declared(&self) -> Option<&CostDeclaration> {
        self.declared.as_ref()
    }

    /// The fields this bound priced a collection method on. `LAN-127`.
    #[must_use]
    pub fn collection_fields(&self) -> &[String] {
        &self.collection_fields
    }

    /// The parameters as written, in order, receiver first for a method.
    #[must_use]
    pub fn parameters(&self) -> &[String] {
        &self.parameters
    }

    /// Whether a subclass in this module redefines this method. `LAN-116`.
    #[must_use]
    pub const fn overridden_in_module(&self) -> bool {
        self.overridden_in_module
    }

    /// The class this is a method of, or `None` for a module-level function.
    ///
    /// `LAN-104`. [`Self::name`] already carries the qualifier
    /// (`Class.method`); this is the class on its own, for a consumer that
    /// groups by it.
    #[must_use]
    pub fn class(&self) -> Option<&str> {
        self.class.as_deref()
    }

    /// The function's name, as written.
    #[must_use]
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Where the `def` is.
    #[must_use]
    pub const fn location(&self) -> &Location {
        &self.location
    }

    /// The translated program, ready for [`landav_its::lower`].
    #[must_use]
    pub const fn program(&self) -> &SourceProgram {
        &self.program
    }

    /// The translated program, by value.
    #[must_use]
    pub fn into_program(self) -> SourceProgram {
        self.program
    }
}
