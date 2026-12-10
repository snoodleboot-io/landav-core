//! LAN-9, the reading half: a `@cost` declaration is found and parsed.
//!
//! | behaviour | asserted by |
//! |---|---|
//! | the shapes a user will actually write | [`the_declarations_a_user_writes_all_parse`] |
//! | `**` beside `^`, because the declaration is Python | [`a_python_exponent_is_read_like_a_caret`] |
//! | juxtaposition multiplies | [`juxtaposition_multiplies`] |
//! | an `O(...)` wrapper is optional | [`an_o_wrapper_is_accepted_and_ignored`] |
//! | a malformed declaration is carried, never dropped | [`a_malformed_declaration_is_reported_and_not_treated_as_absent`] |
//! | a declaration reaches the lowered function | [`a_declaration_on_a_def_reaches_the_lowered_function`] |
//! | a dotted decorator is recognised | [`a_dotted_cost_decorator_is_recognised`] |
//! | an unrelated decorator is not | [`an_unrelated_decorator_declares_nothing`] |

// See `common/mod.rs` for why the panic lints are relaxed in test code.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::path::Path;

use landav_python::cost_declaration::CostDeclaration;
use landav_python::cost_expression::{MAX_EXPONENT, parse};
use landav_python::cost_expression_error::CostExpressionError;
use landav_python::lower_module;

/// The declaration on `source`'s single function.
fn declaration_of(source: &str) -> Option<CostDeclaration> {
    let functions = lower_module(Path::new("case.py"), source).expect("the source parses");
    functions
        .into_iter()
        .next()
        .expect("one function")
        .declared()
        .cloned()
}

#[test]
fn the_declarations_a_user_writes_all_parse() {
    // Arrange / Act / Assert — each of these must be readable, because each is
    // a thing somebody will type on the first day.
    for text in [
        "1",
        "n",
        "n^2",
        "n*m",
        "n + m",
        "log n",
        "log(n)",
        "n log n",
        "2^n",
        "max(n, m)",
        "n^2 + n + 1",
        "(n + m)^2",
        "n * log(n * m)",
    ] {
        assert!(parse(text).is_ok(), "`{text}` should be a readable bound");
    }
}

#[test]
fn a_python_exponent_is_read_like_a_caret() {
    // Arrange / Act / Assert — the declaration is a string in Python source,
    // so `n**2` is what a Python programmer's fingers produce.
    assert_eq!(parse("n**2").unwrap(), parse("n^2").unwrap());
}

#[test]
fn juxtaposition_multiplies() {
    // Arrange / Act / Assert — `n log n` is how the quantity is written
    // everywhere outside a program.
    assert_eq!(parse("n log n").unwrap(), parse("n * log(n)").unwrap());
}

#[test]
fn an_o_wrapper_is_accepted_and_ignored() {
    // Arrange / Act / Assert
    assert_eq!(parse("O(n^2)").unwrap(), parse("n^2").unwrap());
}

#[test]
fn a_constant_declaration_is_the_constant_class() {
    // Arrange / Act / Assert — every positive constant is one growth class, so
    // the parser need not preserve which, but it must accept it.
    assert!(parse("1").is_ok());
    assert!(parse("100").is_ok());
}

#[test]
fn an_exponent_beyond_the_limit_is_refused_rather_than_expanded() {
    // Arrange — `n^k` is a product of `k` copies, because the algebra's
    // `Trans` is a constant base raised to a bound and not the reverse.
    let text = format!("n^{}", MAX_EXPONENT + 1);

    // Act
    let verdict = parse(&text);

    // Assert
    assert_eq!(
        verdict,
        Err(CostExpressionError::ExponentTooLarge {
            found: MAX_EXPONENT + 1,
            limit: MAX_EXPONENT,
        })
    );
}

#[test]
fn nonsense_is_refused_with_the_text_that_caused_it() {
    // Arrange / Act / Assert
    assert!(parse("n^").is_err());
    assert!(parse("").is_err());
    assert!(parse("n +").is_err());
    assert!(parse("n)").is_err());
    assert!(matches!(
        parse("n @ m"),
        Err(CostExpressionError::UnexpectedCharacter { found: '@' })
    ));
}

#[test]
fn a_declaration_on_a_def_reaches_the_lowered_function() {
    // Arrange
    let source = "\
@cost(\"n^2\")
def quadratic(n: int) -> int:
    return n
";

    // Act
    let declared = declaration_of(source);

    // Assert
    match declared {
        Some(CostDeclaration::Declared { text, bound }) => {
            assert_eq!(text, "n^2");
            assert_eq!(bound, parse("n^2").unwrap());
        }
        other => panic!("expected a parsed declaration, got {other:?}"),
    }
}

#[test]
fn a_dotted_cost_decorator_is_recognised() {
    // Arrange — `@landav.cost(...)` is the same declaration, read the same way
    // the crate already reads `@staticmethod`.
    let source = "\
@landav.cost(\"n\")
def linear(n: int) -> int:
    return n
";

    // Act / Assert
    assert!(declaration_of(source).is_some());
}

#[test]
fn an_unrelated_decorator_declares_nothing() {
    // Arrange
    let source = "\
@staticmethod
def plain(n: int) -> int:
    return n
";

    // Act / Assert
    assert!(declaration_of(source).is_none());
}

#[test]
fn a_bare_cost_decorator_with_no_argument_declares_nothing() {
    // Arrange — a bare `@cost` is some other decorator sharing the name, and
    // refusing it would be a false diagnostic.
    let source = "\
@cost
def plain(n: int) -> int:
    return n
";

    // Act / Assert
    assert!(declaration_of(source).is_none());
}

#[test]
fn a_malformed_declaration_is_reported_and_not_treated_as_absent() {
    // Arrange — the failure this guards against is silent: a user who writes a
    // broken contract and sees a clean run has been told their bound holds
    // when nothing was checked.
    let source = "\
@cost(\"n^\")
def broken(n: int) -> int:
    return n
";

    // Act
    let declared = declaration_of(source);

    // Assert
    match declared {
        Some(CostDeclaration::Unreadable { text, .. }) => assert_eq!(text, "n^"),
        other => panic!("expected an unreadable declaration, got {other:?}"),
    }
}

#[test]
fn a_declaration_that_is_not_a_single_string_is_unreadable_not_absent() {
    // Arrange — `@cost(n)` is contract-shaped, so the user hears back about it
    // rather than having it silently ignored.
    let source = "\
@cost(n)
def odd(n: int) -> int:
    return n
";

    // Act / Assert
    assert!(matches!(
        declaration_of(source),
        Some(CostDeclaration::Unreadable { .. })
    ));
}
