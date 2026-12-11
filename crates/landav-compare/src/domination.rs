//! The comparator itself: the four stages, in order.

use landav_bound::{Bound, BoundKind, Nat};

use crate::comparison::Comparison;
use crate::expansion::{Expanded, expand};
use crate::expansion_budget::ExpansionBudget;
use crate::monomial::Monomial;
use crate::monomial_order::MonomialOrder;
use crate::unknown_reason::UnknownReason;
use crate::witness::Witness;

/// Compares two bounds asymptotically, with the default budget.
#[must_use]
pub fn compare(left: &Bound, right: &Bound) -> Comparison {
    compare_with(left, right, ExpansionBudget::DEFAULT)
}

/// Compares two bounds asymptotically.
///
/// # What "dominates" means here
///
/// Domination is `Theta`-domination: constant factors and lower-order terms
/// are *not* information this comparator keeps. `3n^2 + 5n` and `n^2` are
/// equal, and that is the point - a `@cost("n^2")` contract against a derived
/// `3n^2 + 5n` is the most likely thing a user will ever write, and a
/// pointwise comparator would fail it.
///
/// This is a deliberate difference from the rest of `landav-bound`, where
/// every operator is pointwise and `omega` is a lattice top rather than a
/// magnitude. The two readings must not be confused, which is the other reason
/// this lives in its own crate.
#[must_use]
pub fn compare_with(left: &Bound, right: &Bound, budget: ExpansionBudget) -> Comparison {
    // `omega` is the top of the lattice, not a growth class, so it is settled
    // before anything is expanded. A bound that reaches here carrying `omega`
    // established no finite bound at all, and no finite bound dominates it.
    match (is_top(left), is_top(right)) {
        (true, true) => return Comparison::Equal,
        (true, false) => return Comparison::Dominates,
        (false, true) => return Comparison::DominatedBy,
        (false, false) => {}
    }

    let (left, right) = match (expand(left, budget), expand(right, budget)) {
        (Ok(left), Ok(right)) => (left, right),
        (Err(why), _) | (_, Err(why)) => return Comparison::Unknown(why),
    };

    compare_expanded(&left, &right, budget)
}

/// `true` iff the bound carries `omega` anywhere.
///
/// The smart constructors absorb `omega` through sums, maxima and products, so
/// in practice it arrives at the root - but a transcendental's argument is not
/// folded that way, so the walk is done rather than assumed. Its depth is
/// capped by `landav_bound::MAX_DEPTH`, which every node carries a
/// constructor-computed depth against.
fn is_top(bound: &Bound) -> bool {
    match bound.kind() {
        BoundKind::Const(Nat::Omega) => true,
        BoundKind::Const(Nat::Fin(_)) | BoundKind::Var(_) => false,
        BoundKind::Sum(terms) | BoundKind::Prod(terms) => terms.as_slice().iter().any(is_top),
        BoundKind::Max(terms) => terms.as_slice().iter().any(is_top),
        BoundKind::Trans { arg, .. } => is_top(arg),
    }
}

/// Stages 1 to 3, over two expanded sides.
///
/// # Why coverage both ways rather than one comparison
///
/// A side's growth is the growth of its largest monomial, so `left` dominates
/// `right` exactly when every monomial of `right` is covered by some monomial
/// of `left`. Asking that in both directions gives all four answers from one
/// mechanism: covered both ways is equality, one way is domination, and
/// neither way is incomparability - with the uncovered monomials on each side
/// serving as the witness, which is why [`Witness`] needed no extra work to
/// compute.
fn compare_expanded(left: &Expanded, right: &Expanded, budget: ExpansionBudget) -> Comparison {
    let right_uncovered = match uncovered(right, left, budget) {
        Ok(uncovered) => uncovered,
        Err(why) => return Comparison::Unknown(why),
    };
    let left_uncovered = match uncovered(left, right, budget) {
        Ok(uncovered) => uncovered,
        Err(why) => return Comparison::Unknown(why),
    };

    match (left_uncovered, right_uncovered) {
        (None, None) => Comparison::Equal,
        (Some(_), None) => Comparison::Dominates,
        (None, Some(_)) => Comparison::DominatedBy,
        (Some(left_only), Some(right_only)) => {
            Comparison::Incomparable(Witness::new(left_only.clone(), right_only.clone()))
        }
    }
}

/// The first monomial of `these` that no monomial of `those` covers, if there
/// is one.
///
/// Refuses only when it *matters*: an undecided pair is irrelevant if some
/// other monomial covers the term anyway, so the undecided reason is held and
/// returned at the end rather than thrown on sight. That is the difference
/// between a comparator that refuses on a stray logarithm and one that refuses
/// on a logarithm it actually needed to read.
///
/// # "No member covers it" is not "the side does not cover it"
///
/// A side's growth is the maximum of its monomials, so a monomial can lie
/// under that maximum while no single member dominates it. Reporting such a
/// term as uncovered would make [`compare_expanded`] return
/// [`Comparison::Incomparable`] - a *proved* negative result, which
/// `landav-cli` turns into a contract violation - on a pair that is in fact
/// ordered. So a term no member covers is first offered to
/// [`crate::hull::under_the_maximum`], which proves coverage by the maximum
/// when the term's exponent vector lies under a convex combination of two
/// members'; an uncovered verdict still needs [`Monomial::escapes`] to prove
/// it, and anything neither proves refuses. `LAN-137`.
fn uncovered<'a>(
    these: &'a [Monomial],
    those: &[Monomial],
    budget: ExpansionBudget,
) -> Result<Option<&'a Monomial>, UnknownReason> {
    let mut held: Option<UnknownReason> = None;

    for this in these {
        let mut covered = false;
        let mut undecided: Option<UnknownReason> = None;

        for that in those {
            match that.compare(this, budget) {
                MonomialOrder::Equal | MonomialOrder::Dominates => {
                    covered = true;
                    break;
                }
                MonomialOrder::Undecided(why) => undecided = undecided.or(Some(why)),
                MonomialOrder::DominatedBy | MonomialOrder::Incomparable => {}
            }
        }

        // No member covers it alone; the maximum of them may. Asked before an
        // undecided member is held against the term, because the proof uses
        // none of the member comparisons: covered is covered, whatever one
        // pair could not decide. See `crate::hull` for why it is a proof.
        // `LAN-137`.
        if covered || crate::hull::under_the_maximum(this, those) {
            continue;
        }
        if let Some(why) = undecided {
            held = held.or(Some(why));
            continue;
        }
        // No single monomial covers this one, which is *not* the same as the
        // side not covering it: a side's growth is the maximum of its
        // monomials, and `n*m` lies under `max(n^2, m^2)` without lying under
        // either arm. So this may only be reported uncovered on a proof.
        // `LAN-137`.
        if this.escapes(those) || crate::hull::escapes_the_pair(this, those) {
            return Ok(Some(this));
        }
        held = held.or(Some(UnknownReason::MaybeUnderTheMaximum));
    }

    match held {
        Some(why) => Err(why),
        None => Ok(None),
    }
}
