//! Finding a `@cost` declaration on a function.

use ruff_python_ast::{self as ast, Expr};

use crate::cost_declaration::CostDeclaration;
use crate::cost_expression::parse;

/// The `@cost(...)` declaration among `decorators`, if there is one.
///
/// # What counts as the decorator
///
/// The attribute name, so `@cost("n")`, `@landav.cost("n")` and
/// `@contracts.cost("n")` are all recognised - the same reading
/// [`super::lowering`] already uses for `@staticmethod`. A decorator is
/// matched on its spelling rather than resolved to a definition, which is the
/// standing limitation of every decorator rule in this crate: a user who
/// shadows the name gets a declaration read that they did not mean. The cost
/// of the alternative - resolving the import - is not worth paying for a
/// decorator whose whole purpose is to be recognised.
///
/// # Why the first one wins
///
/// Two `@cost` declarations on one function are contradictory, and the right
/// response is to say so rather than to pick. That is the driver's call, so
/// this returns the first and [`declared_costs`] exposes the count.
#[must_use]
pub fn declared_cost(decorators: &[ast::Decorator]) -> Option<CostDeclaration> {
    declared_costs(decorators).into_iter().next()
}

/// Every `@cost` declaration among `decorators`, in source order.
#[must_use]
pub fn declared_costs(decorators: &[ast::Decorator]) -> Vec<CostDeclaration> {
    crate::syntax::decorator_expressions(decorators)
        .filter_map(declaration_of)
        .collect()
}

/// One decorator read as a declaration, if it is one.
fn declaration_of(decorator: &Expr) -> Option<CostDeclaration> {
    let Expr::Call(call) = decorator else {
        // A bare `@cost` with no argument declares nothing. It is not an
        // error here: it is some other decorator that happens to share the
        // name, and refusing it would be a false diagnostic.
        return None;
    };

    let named = match call.func.as_ref() {
        Expr::Name(name) => name.id.as_str(),
        Expr::Attribute(attribute) => attribute.attr.as_str(),
        _ => return None,
    };
    if named != "cost" {
        return None;
    }

    // Exactly one positional string. `@cost("n", "m")` is not a bound and
    // neither is `@cost(n)`; both are read as a declaration that cannot be
    // parsed rather than as no declaration at all, so that a user who wrote
    // something contract-shaped always hears back about it.
    let text = match call.arguments.args.as_ref() {
        [Expr::StringLiteral(literal)] => literal.value.to_str().to_owned(),
        _ => {
            return Some(CostDeclaration::Unreadable {
                text: String::new(),
                why: crate::cost_expression_error::CostExpressionError::Unexpected {
                    wanted: "a single string, as in `@cost(\"n log n\")`",
                    found: "something else".to_owned(),
                },
            });
        }
    };

    Some(match parse(&text) {
        Ok(bound) => CostDeclaration::Declared { text, bound },
        Err(why) => CostDeclaration::Unreadable { text, why },
    })
}
