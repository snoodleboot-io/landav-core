//! [`HardyLevel`] - the coarse stratification that decides most comparisons
//! without any geometry.

/// Where a monomial sits in the Hardy hierarchy.
///
/// The order of the variants **is** the domination order between levels, and
/// `derive(Ord)` is load bearing here: a higher level dominates a lower one at
/// every base and every coefficient, so a single `cmp` settles
/// `2^n` against `n^1000` with no exponent arithmetic at all.
///
/// This is stage 1 of the comparator and it is deliberately coarse. Most real
/// comparisons - a polynomial against a polynomial - land in the same level
/// and fall through to the polytope stage.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HardyLevel {
    /// No variable factor: a constant.
    Constant,
    /// Logarithmic factors only - `log n`, `log^2 n`.
    Polylog,
    /// At least one variable raised to a positive power.
    Polynomial,
    /// At least one exponential factor.
    Exponential,
}
