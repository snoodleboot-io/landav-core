//! [`Body`] - what a `def`'s body holds, as a fact about the source.

use ruff_python_ast::{Expr, Stmt};

/// The shape of a function's body, after a leading docstring.
///
/// # Why the tool counts these at all
///
/// `LAN-136`. An empty body costs nothing, and the bound the tool derives for
/// one - `0` - is correct. The trouble is the aggregate. On a venv corpus 60%
/// of the functions with an `exact` bound were `@overload` stubs, protocol
/// declarations and `pass`, so "exact bounds on 6,427 functions" read as 6,427
/// costs proved when 3,849 of them were functions with nothing in them to
/// cost. A headline that moves with stub density moves for reasons that have
/// nothing to do with the analysis, and it hid a real soundness bug for a
/// release: a caller composing an `@overload` stub's `0` looked normal because
/// stubs were first-class members of the count.
///
/// So the shape is recorded per function and the reports count both ways. No
/// bound changes because of it.
///
/// # What counts as trivial
///
/// Only what does nothing when run: `pass`, `...` as a statement, and the
/// docstring. A body of `raise NotImplementedError` is *not* trivial - it
/// does something, and its bound is whatever the analysis says it is. Neither
/// is a string expression anywhere but first: only the first is a docstring.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Body {
    /// Nothing after the docstring. Only reachable *with* a docstring, since
    /// Python does not parse a `def` with an empty body.
    Docstring,
    /// Only `pass`, possibly mixed with `...`.
    Pass,
    /// Only `...`: the `@overload` and protocol spelling.
    Ellipsis,
    /// At least one statement that does something.
    Statements,
}

impl Body {
    /// Classify a function body.
    #[must_use]
    pub fn of(body: &[Stmt]) -> Self {
        let rest = match body.split_first() {
            Some((Stmt::Expr(first), rest)) if matches!(*first.value, Expr::StringLiteral(_)) => {
                rest
            }
            _ => body,
        };
        if rest.is_empty() {
            return Self::Docstring;
        }
        let mut passes = false;
        for statement in rest {
            match statement {
                Stmt::Pass(_) => passes = true,
                Stmt::Expr(bare) if matches!(*bare.value, Expr::EllipsisLiteral(_)) => {}
                _ => return Self::Statements,
            }
        }
        if passes { Self::Pass } else { Self::Ellipsis }
    }

    /// Whether running the body does nothing.
    #[must_use]
    pub const fn is_trivial(self) -> bool {
        !matches!(self, Self::Statements)
    }

    /// The stable name a report carries: `docstring`, `pass`, `ellipsis` or
    /// `statements`. Named, never coded, as everything in the machine shape is.
    #[must_use]
    pub const fn tag(self) -> &'static str {
        match self {
            Self::Docstring => "docstring",
            Self::Pass => "pass",
            Self::Ellipsis => "ellipsis",
            Self::Statements => "statements",
        }
    }
}

#[cfg(test)]
#[allow(clippy::panic, clippy::expect_used)]
mod tests {
    use super::Body;

    fn body_of(source: &str) -> Body {
        let parsed = ruff_python_parser::parse_unchecked(
            source,
            ruff_python_parser::ParseOptions::from(ruff_python_parser::Mode::Module),
        );
        assert!(parsed.errors().is_empty(), "the fixture must parse");
        let Some(module) = parsed.syntax().as_module() else {
            panic!("a module was asked for");
        };
        let Some(ruff_python_ast::Stmt::FunctionDef(function)) = module.body.first() else {
            panic!("the fixture must open with a def");
        };
        Body::of(&function.body)
    }

    #[test]
    fn a_docstring_alone_is_trivial() {
        assert_eq!(body_of("def f():\n    \"\"\"Doc.\"\"\"\n"), Body::Docstring);
    }

    #[test]
    fn pass_and_ellipsis_are_told_apart() {
        assert_eq!(body_of("def f():\n    pass\n"), Body::Pass);
        assert_eq!(body_of("def f(): ...\n"), Body::Ellipsis);
        assert_eq!(
            body_of("def f():\n    \"\"\"Doc.\"\"\"\n    ...\n"),
            Body::Ellipsis
        );
        assert_eq!(body_of("def f():\n    ...\n    pass\n"), Body::Pass);
    }

    #[test]
    fn anything_that_runs_is_a_body() {
        assert_eq!(
            body_of("def f():\n    raise NotImplementedError\n"),
            Body::Statements
        );
        assert_eq!(body_of("def f():\n    return 0\n"), Body::Statements);
        assert_eq!(
            body_of("def f():\n    pass\n    return 0\n"),
            Body::Statements
        );
    }

    /// Only the first string is a docstring. A second one does nothing either,
    /// but it is not a stub spelling, and the line is drawn where `LAN-136`
    /// measured it: strip the docstring, then look at what is left. Erring
    /// this way can only make the with-a-body count larger, never smaller.
    #[test]
    fn a_second_string_is_not_a_docstring() {
        assert_eq!(
            body_of("def f():\n    \"\"\"Doc.\"\"\"\n    \"more\"\n"),
            Body::Statements
        );
    }

    #[test]
    fn only_statements_are_not_trivial() {
        for body in [Body::Docstring, Body::Pass, Body::Ellipsis] {
            assert!(body.is_trivial());
        }
        assert!(!Body::Statements.is_trivial());
    }
}
