//! [`CostDeclaration`] - what a `@cost` decorator said, readable or not.

use landav_bound::Bound;

use crate::cost_expression_error::CostExpressionError;

/// A `@cost` declaration found on a function.
///
/// # Why an unreadable declaration is a variant and not a dropped value
///
/// A contract the tool cannot parse must never read as "no contract". A user
/// who writes `@cost("n^")` and sees a clean run has been told their bound
/// holds, when in fact nothing was checked - which is worse than any
/// violation, because it is a silent one. So a malformed declaration is
/// carried forward as a thing that happened, and the driver reports it.
#[derive(Debug, Clone)]
pub enum CostDeclaration {
    /// The declaration parsed.
    Declared {
        /// The text, as written, for the diagnostic.
        text: String,
        /// The bound it denotes.
        bound: Bound,
    },
    /// The declaration is there and is not a bound.
    Unreadable {
        /// The text, as written.
        text: String,
        /// Why it could not be read.
        why: CostExpressionError,
    },
}

impl CostDeclaration {
    /// The text as the user wrote it.
    #[must_use]
    pub fn text(&self) -> &str {
        match self {
            Self::Declared { text, .. } | Self::Unreadable { text, .. } => text,
        }
    }

    /// The declared bound, when it could be read.
    #[must_use]
    pub const fn bound(&self) -> Option<&Bound> {
        match self {
            Self::Declared { bound, .. } => Some(bound),
            Self::Unreadable { .. } => None,
        }
    }
}
