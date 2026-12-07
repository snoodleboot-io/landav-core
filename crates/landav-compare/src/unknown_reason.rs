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
    ///
    /// Also returned for a shape outside the decided fragment: more than one
    /// exponential on a side over *different* exponents, such as `2^n * 3^m`
    /// against `2^n`. Deciding that needs the sign of
    /// `n*log 2 + m*log 3 - n*log 2` as a linear form over independent
    /// variables, which is a different question from the two this stage
    /// answers.
    #[error("the exponents of two exponential terms are not themselves comparable")]
    ExponentsUndecided,
    /// Exponents that are the same growth class but perhaps not the same
    /// quantity.
    ///
    /// `2^n` against `2^(2n)` is `2^n` against `4^n`, so the constant factor
    /// *inside* an exponent decides the comparison - and a constant factor is
    /// the one thing this comparator discards everywhere else. The exponents
    /// come back `Equal` and that equality is not enough, so this refuses
    /// rather than reading it as equality of the exponentials.
    ///
    /// Identical exponents do not reach here: they are compared by their
    /// bases, exactly.
    #[error(
        "two exponentials have exponents of the same growth class but not          provably the same value, and a constant factor in an exponent changes          the class"
    )]
    ExponentsOnlyAsymptoticallyEqual,
    /// Unequal exponentials beside unequal polynomial or logarithmic factors.
    ///
    /// `3^n` against `2^n * n` is decided - the exponential gain outruns the
    /// polynomial deficit, because both are in `n`. `3^n` against `2^n * m` is
    /// not: at `m = 1` the left wins and at `n = 1` the right does, so they
    /// are incomparable. Telling those apart needs the exponent's variables
    /// checked against the cofactor's, which this stage does not do, so it
    /// decides unequal exponentials only when the rest of the two monomials
    /// matches.
    #[error(
        "two exponentials differ and so do the factors beside them, which this          release decides only when the factors agree"
    )]
    ExponentialCofactorDiffers,
    /// Nested exponentials deeper than the recursion allowance.
    ///
    /// Comparing exponents recurses into a whole bound comparison, which runs
    /// its own coverage check both ways, so each level of nesting at least
    /// doubles the work. `landav_bound::MAX_DEPTH` caps the chain and not the
    /// branching, so the allowance is what keeps a power tower from running
    /// for longer than anyone will wait. See
    /// [`crate::ExpansionBudget::recursion`].
    #[error("two exponentials are nested more deeply than this comparator will follow")]
    ExponentNestingTooDeep,
    /// A term no single monomial covers, which the maximum may still cover.
    ///
    /// `n*m` is at most `max(n, m)^2`, which is `max(n^2, m^2)` - and neither
    /// `n^2` nor `m^2` dominates `n*m` on its own. Reporting the term as
    /// uncovered would make the comparison *incomparable*, a proved negative
    /// result, on a pair that is ordered. Deciding it needs polytope
    /// containment rather than a search for one covering monomial, which
    /// `LAN-137` carries; until then it refuses.
    #[error(
        "no single term covers this one and the maximum of the others may, \
         which needs a containment test this release does not have"
    )]
    MaybeUnderTheMaximum,
    /// An exponential of a logarithm of another base.
    ///
    /// `b^(log_c x)` is `x^(ln b / ln c)`, which is representable only when
    /// `b` is a power of `c`: `4^(log_2 n)` is `n^2` and is rewritten, while
    /// `2^(log_4 n)` is `sqrt(n)` and this algebra has no fractional
    /// exponents. `LAN-138`.
    #[error(
        "an exponential of a logarithm of another base is a fractional power, \
         which this algebra cannot represent"
    )]
    FractionalPower,
    /// An exponent that still carries a logarithm no rewrite normalised.
    ///
    /// `b^(x + y)`, `b^max(x, y)` and `b^(log_c x)` are all broken up, but a
    /// logarithm can sit in a shape none of them reach - `b^(3 * log n)`,
    /// where the constant factor makes the exponent a `Prod`. Taking the
    /// whole exponent as an [`crate::Atom::Exp`] would put a quantity that is
    /// polynomial into the exponential stratum, where the stratum test alone
    /// separates it from every polynomial, so it refuses instead. `LAN-138`.
    #[error(
        "an exponent carries a logarithm in a form this comparator does not \
         normalise, so its degree is unknown"
    )]
    UnnormalisedLogarithmInExponent,
    /// A monomial degree too large to hold exactly.
    ///
    /// `Monomial::multiply` saturates, and two different growth classes that
    /// both saturate would compare `Equal`. Refused rather than clamped.
    #[error("a monomial degree is too large to represent exactly")]
    MonomialDegreeOverflow,
    /// A verdict that a variable's growth contradicts.
    ///
    /// The comparison decides on one Hardy level at a time and returns on the
    /// first that differs, so a variable appearing only at a lower level on
    /// the losing side is never consulted - `n^5` against `log m` returns at
    /// the polynomial level, never seeing a `log m` that `n^5` cannot cover
    /// because `m` grows while `n` stays put. The losing side is now asked
    /// whether it outgrows the winner anywhere, and this is the answer when it
    /// does. `LAN-140`.
    #[error(
        "the level comparison and the per-variable growth rates disagree, so \
         neither verdict is published"
    )]
    GrowthOverlooked,
    /// Bases too large to multiply out exactly.
    ///
    /// Comparing `prod b^k` against `prod b'^k'` is an integer comparison, and
    /// an exact one: floating-point logarithms would make the answer depend on
    /// rounding. A product that overflows `u128` therefore refuses rather than
    /// being approximated.
    #[error("the combined bases of two exponential terms are too large to compare exactly")]
    ExponentialMagnitudeOverflow,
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
