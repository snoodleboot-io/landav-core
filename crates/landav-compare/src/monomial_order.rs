//! [`MonomialOrder`] - the result of comparing two single monomials.

use crate::unknown_reason::UnknownReason;

/// How one monomial stands to another.
///
/// The same four-way shape as [`crate::Comparison`], without a witness:
/// between two *single* monomials the witness is the pair itself, so there is
/// nothing to carry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MonomialOrder {
    /// The same growth class.
    Equal,
    /// The left grows at least as fast, and strictly faster somewhere.
    Dominates,
    /// The right grows at least as fast, and strictly faster somewhere.
    DominatedBy,
    /// Each exceeds the other somewhere.
    Incomparable,
    /// Outside the fragment this release decides.
    Undecided(UnknownReason),
}
