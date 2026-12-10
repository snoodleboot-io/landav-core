//! [`Witness`] - the proof that two bounds are incomparable.

use crate::monomial::Monomial;

/// Why neither side dominates, as the two terms that cross.
///
/// # Why a witness and not a bare "incomparable"
///
/// Incomparability is a *claim about every valuation*: that each side exceeds
/// the other somewhere. The claim is cheap to make and easy to get wrong, and
/// a reader given only the verdict cannot check it. So the comparator carries
/// the evidence it already had to compute.
///
/// The evidence is a pair of monomials: one from the left that no monomial of
/// the right dominates, and one from the right that no monomial of the left
/// dominates. Because every coefficient is non-negative and every variable
/// ranges over `N u {omega}`, a monomial no term on the other side covers grows
/// faster than that whole side along some ray - so `left_only` is a direction
/// where the left wins and `right_only` one where the right does. Two such
/// directions are exactly incomparability.
///
/// For `n * m^2` against `n^2 * m` the witness is the pair itself, which is
/// also the clearest possible explanation to print.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Witness {
    /// A left-hand term the right does not cover.
    left_only: Monomial,
    /// A right-hand term the left does not cover.
    right_only: Monomial,
}

impl Witness {
    /// Records the crossing pair.
    #[must_use]
    pub const fn new(left_only: Monomial, right_only: Monomial) -> Self {
        Self {
            left_only,
            right_only,
        }
    }

    /// The left-hand term the right does not cover.
    #[must_use]
    pub const fn left_only(&self) -> &Monomial {
        &self.left_only
    }

    /// The right-hand term the left does not cover.
    #[must_use]
    pub const fn right_only(&self) -> &Monomial {
        &self.right_only
    }
}
