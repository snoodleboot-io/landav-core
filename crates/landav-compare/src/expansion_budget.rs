//! [`ExpansionBudget`] - the cap that keeps distribution from exploding.

/// How many monomials an expansion may produce before it refuses.
///
/// # Why there is a budget at all
///
/// `landav-bound`'s normal form is the **factored** one: its e-graph cost
/// minimises tree size, so `x*y + x*z` normalises to `x * (y + z)`. This
/// comparator needs the opposite - a sum of monomials, because that is what a
/// componentwise exponent comparison is defined over - so it has to distribute
/// what the normaliser deliberately factored.
///
/// Distribution is exponential in the number of factors: `(a+b)*(c+d)*(e+f)`
/// is eight monomials from six leaves, and a bound assembled from a long
/// product of sums grows the same way. The budget is the only thing between a
/// deeply factored bound and an unbounded allocation, and exceeding it yields
/// [`crate::UnknownReason::ExpansionBudget`] - a refusal, never a truncated
/// expansion, because a comparison over *some* of the monomials would be a
/// wrong answer rather than a missing one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExpansionBudget {
    monomials: usize,
}

impl ExpansionBudget {
    /// The default cap.
    ///
    /// Chosen to be far above anything the engine produces for real code -
    /// the widest bound in either corpus expands to a double-digit count -
    /// while still being a number rather than a hope.
    pub const DEFAULT: Self = Self { monomials: 4096 };

    /// A cap of `monomials`.
    #[must_use]
    pub const fn new(monomials: usize) -> Self {
        Self { monomials }
    }

    /// The cap.
    #[must_use]
    pub const fn monomials(self) -> usize {
        self.monomials
    }
}

impl Default for ExpansionBudget {
    fn default() -> Self {
        Self::DEFAULT
    }
}
