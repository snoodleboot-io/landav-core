//! [`Comparison`] - the four-valued answer, and why it has four values.

use crate::unknown_reason::UnknownReason;
use crate::witness::Witness;

/// What comparing two bounds concluded.
///
/// # Why four values and not three
///
/// The obvious enum is `Less | Greater | Equal`, and it is wrong twice over.
///
/// First, two bounds can be genuinely **incomparable**: `n * m^2` and
/// `n^2 * m` each exceed the other somewhere, so neither dominates and the
/// question has a definite negative answer. That is a *result*, and it is
/// available for free from the geometry - the ticket (`F-018`) makes exactly
/// this point.
///
/// Second, the comparator can **fail to decide**. Expansion can exhaust its
/// budget, and a shape can fall outside what the stratification and the
/// polytope reach. That is a *refusal*, not a result.
///
/// Collapsing those two into one value would be the same mistake as reporting
/// `inconclusive` as a clean run: it would let "we proved there is no
/// relationship" and "we could not tell" print identically, and a `@cost`
/// contract (`F-014`) must fail closed on the second while reporting a real
/// violation on the first. So they are separate variants, and
/// [`Comparison::is_decided`] is the only way to ask the collapsed question.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Comparison {
    /// The two bounds are equal everywhere.
    Equal,
    /// The left dominates: `left >= right` at every valuation.
    ///
    /// Read "dominates" as "is the weaker claim": a dominating bound is the
    /// larger cost, so it is the one a contract is allowed to declare.
    Dominates,
    /// The right dominates: `left <= right` at every valuation.
    DominatedBy,
    /// Neither dominates, **proved**, with the pair of terms that cross.
    Incomparable(Witness),
    /// Not decided. Carries why, because a refusal a user cannot act on is
    /// indistinguishable from a bug.
    Unknown(UnknownReason),
}

impl Comparison {
    /// `true` for every variant but [`Comparison::Unknown`].
    ///
    /// The question "did the comparator answer" is asked often enough to
    /// deserve a name, and spelling it `!matches!(c, Unknown(_))` at each call
    /// site is how a refusal gets quietly treated as a negative result.
    #[must_use]
    pub const fn is_decided(&self) -> bool {
        !matches!(self, Self::Unknown(_))
    }

    /// `true` iff the left is a sound upper bound for the right - that is,
    /// iff `right <= left` everywhere.
    ///
    /// This is the question a contract check asks: the declared bound must
    /// dominate the derived one. [`Comparison::Equal`] satisfies it;
    /// [`Comparison::Unknown`] does not, and must not be read as a pass.
    #[must_use]
    pub const fn left_covers_right(&self) -> bool {
        matches!(self, Self::Equal | Self::Dominates)
    }
}
