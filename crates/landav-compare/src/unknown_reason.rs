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
    /// A `log` whose argument is not a bare variable.
    ///
    /// Expansion normalises a logarithm until its argument is one - see
    /// [`crate::expansion`] - so this is unreachable from [`crate::compare`]
    /// and is the enforcement point for a [`crate::Monomial`] assembled by
    /// hand, which anything may do through its public constructors.
    #[error("a logarithm's argument is not a variable, so it is outside the comparable fragment")]
    LogArgumentUndecided,
    /// A logarithm of a logarithm.
    ///
    /// `log(log n)` is a real growth class and the refusal is not about
    /// representing it: [`crate::Atom::Log`] holds a whole bound and would
    /// take it. It is about *placing* it. The polylog stratum is compared
    /// componentwise over atoms treated as independent, and `log(log n)` is
    /// not independent of `log n` - it is strictly below it. A componentwise
    /// test would return incomparable, which is a false claim rather than a
    /// missing one, so the stratum has to learn an internal order before this
    /// case can be answered.
    #[error("a logarithm of a logarithm is outside the comparable fragment")]
    NestedLogarithm,
}
