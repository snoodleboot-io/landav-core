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
///
/// # Why there is a second allowance
///
/// Comparing two exponentials by their exponents recurses into a whole bound
/// comparison, and that comparison runs its coverage check in *both*
/// directions - so each level of nesting at least doubles the work, and each
/// re-expands from scratch. `landav_bound::MAX_DEPTH` is 512, which caps the
/// chain and not the branching, so a power tower of forty nodes would run for
/// longer than anyone will wait. The monomial cap cannot see this: it is
/// per-expansion and is handed down intact, so no number of nested
/// comparisons ever exceeds it.
///
/// [`Self::recursion`] bounds the nesting instead. It is small because the
/// shapes that need it are rare - `2^(2^n)` is not a bound the engine
/// produces - and because exceeding it refuses, which is cheap and honest.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExpansionBudget {
    monomials: usize,
    recursion: u8,
}

impl ExpansionBudget {
    /// The default cap.
    ///
    /// Chosen to be far above anything the engine produces for real code -
    /// the widest bound in either corpus expands to a double-digit count -
    /// while still being a number rather than a hope.
    pub const DEFAULT: Self = Self {
        monomials: 4096,
        recursion: 4,
    };

    /// A cap of `monomials`, with the default recursion allowance.
    #[must_use]
    pub const fn new(monomials: usize) -> Self {
        Self {
            monomials,
            ..Self::DEFAULT
        }
    }

    /// The cap.
    #[must_use]
    pub const fn monomials(self) -> usize {
        self.monomials
    }

    /// How many more levels of nested comparison are allowed.
    #[must_use]
    pub const fn recursion(self) -> u8 {
        self.recursion
    }

    /// This budget with one level of recursion spent, or `None` at the bottom.
    #[must_use]
    pub const fn descend(self) -> Option<Self> {
        match self.recursion.checked_sub(1) {
            Some(recursion) => Some(Self { recursion, ..self }),
            None => None,
        }
    }
}

impl Default for ExpansionBudget {
    fn default() -> Self {
        Self::DEFAULT
    }
}
