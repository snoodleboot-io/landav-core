//! [`CostExpressionError`] - why a declared bound could not be read.

/// Why the text of a `@cost` declaration is not a bound.
///
/// Every variant names the offending text, because a contract is something a
/// person typed and the diagnostic has to point at what they typed rather
/// than at the parser's internal state.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum CostExpressionError {
    /// The declaration is empty, or `O()` with nothing in it.
    #[error("a `@cost` declaration cannot be empty")]
    Empty,
    /// A character that cannot appear in a bound.
    #[error("`{found}` cannot appear in a bound")]
    UnexpectedCharacter {
        /// The character.
        found: char,
    },
    /// A token where another was needed.
    #[error("expected {wanted} but found `{found}`")]
    Unexpected {
        /// What the grammar needed here.
        wanted: &'static str,
        /// What was there instead.
        found: String,
    },
    /// Text after a complete bound.
    #[error("`{rest}` is left over after a complete bound")]
    TrailingText {
        /// The leftover text.
        rest: String,
    },
    /// A number too large to be a magnitude.
    #[error("`{found}` is too large to be a bound")]
    NumberTooLarge {
        /// The number, as written.
        found: String,
    },
    /// An exponent this crate will not expand.
    ///
    /// `n^k` is represented as a product of `k` copies of `n`, because the
    /// algebra's `Trans` constructor is `base^arg` - a *constant* base raised
    /// to a bound - and not a bound raised to a constant. So a declared
    /// exponent costs that many nodes, and a declaration of `n^1000000` would
    /// exhaust the algebra's own depth and node budgets rather than being
    /// rejected cleanly here.
    #[error("an exponent of {found} is larger than the limit of {limit}")]
    ExponentTooLarge {
        /// The exponent asked for.
        found: u64,
        /// The largest this crate will expand.
        limit: u64,
    },
    /// A base outside what the algebra accepts for `base^arg` or `log_base`.
    #[error("`{found}` is not a usable base; a base must be at least 2")]
    BadBase {
        /// The base asked for.
        found: u64,
    },
    /// The algebra refused the assembled bound.
    #[error("the declared bound is not representable: {why}")]
    NotRepresentable {
        /// What the algebra said.
        why: String,
    },
}
