//! [`UnknownReason`] - why the comparator refused to answer.

/// Why a comparison came back [`crate::Comparison::Unknown`].
///
/// Every variant names something a person could act on: raise a budget,
/// simplify a bound, or accept that the shape is outside this release's
/// fragment. "Unknown" with no reason would be indistinguishable from a bug in
/// the comparator, which is the failure mode this enum exists to prevent.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum UnknownReason {
    /// Expansion to a sum of monomials exceeded the term budget.
    ///
    /// Distribution is exponential in the worst case - `(a+b)*(c+d)*(e+f)`
    /// doubles per factor - so the budget is the only thing standing between a
    /// deeply factored bound and an unbounded allocation. Hitting it is a
    /// refusal and never a guess.
    #[error(
        "expanding the bound needed more than {budget} monomials; \
         it is too deeply factored for this comparator"
    )]
    ExpansionBudget {
        /// The budget that was exceeded.
        budget: usize,
    },
    /// Two exponential terms whose exponents are themselves not comparable.
    ///
    /// `2^f` against `2^g` is decided by comparing `f` with `g`, so the
    /// recursion inherits whatever the inner comparison returned. When that is
    /// itself undecided there is nothing further to try.
    #[error("the exponents of two exponential terms are not themselves comparable")]
    ExponentsUndecided,
    /// A `log` whose argument is not a variable or a constant.
    ///
    /// `log(n)` and `log(n * m)` are tractable; `log` of an arbitrary bound is
    /// compared by its argument, and when the arguments are incomparable the
    /// logs are left undecided rather than assumed.
    #[error("a logarithm's argument is outside the comparable fragment")]
    LogArgumentUndecided,
}
