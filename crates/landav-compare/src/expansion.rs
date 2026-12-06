//! Stage 0 - expanding a [`Bound`] into the monomials a comparison is defined
//! over.

use landav_bound::{Bound, BoundKind, Nat, TransKind};

use crate::atom::Atom;
use crate::canonical_key::CanonicalKey;
use crate::expansion_budget::ExpansionBudget;
use crate::monomial::Monomial;
use crate::unknown_reason::UnknownReason;

/// A bound as the monomials it is the maximum of.
///
/// # Why a sum and a `max` expand the same way
///
/// For non-negative quantities `max(a, b) <= a + b <= 2 * max(a, b)`, so a sum
/// and a maximum of the same terms are the same growth class, and an
/// asymptotic comparator must not distinguish them. That collapses two of the
/// six constructors into one case: both contribute the union of their
/// operands' monomials, and nothing downstream needs to know which it came
/// from.
///
/// It is worth saying plainly because the opposite is also true and more
/// commonly assumed: *pointwise*, `max` and `+` are quite different, and a
/// comparator deciding `>=` at every valuation rather than `Theta` would need
/// to keep them apart.
pub type Expanded = Vec<Monomial>;

/// Expands `bound`, or refuses.
///
/// An empty result is the zero class: `Const(0)` means "proved to cost
/// nothing", and nothing dominates less than that.
pub fn expand(bound: &Bound, budget: ExpansionBudget) -> Result<Expanded, UnknownReason> {
    let mut out = Vec::new();
    push_monomials(bound, &mut out, budget)?;
    Ok(out)
}

/// Appends `bound`'s monomials to `out`.
///
/// Recursion is bounded by `landav_bound::MAX_DEPTH`, which every `Bound`
/// carries a constructor-computed depth against, so the depth of this walk is
/// capped by construction rather than by trust.
fn push_monomials(
    bound: &Bound,
    out: &mut Expanded,
    budget: ExpansionBudget,
) -> Result<(), UnknownReason> {
    match bound.kind() {
        BoundKind::Const(Nat::Fin(0)) => {}
        BoundKind::Const(_) => out.push(Monomial::constant()),
        BoundKind::Var(var) => {
            let mut monomial = Monomial::constant();
            monomial.multiply(Atom::Var(var.clone()), 1);
            out.push(monomial);
        }
        // A sum and a `max` are the same class; see [`Expanded`].
        BoundKind::Sum(terms) => {
            for term in terms.as_slice() {
                push_monomials(term, out, budget)?;
            }
        }
        BoundKind::Max(terms) => {
            for term in terms.as_slice() {
                push_monomials(term, out, budget)?;
            }
        }
        BoundKind::Prod(terms) => {
            let mut product = vec![Monomial::constant()];
            for term in terms.as_slice() {
                let factor = expand(term, budget)?;
                product = distribute(&product, &factor, budget)?;
            }
            out.extend(product);
        }
        BoundKind::Trans { kind, base, arg } => {
            let inner = expand(arg, budget)?;
            // A transcendental over something that does not grow is itself a
            // constant: `2^3` and `log(7)` are both magnitudes, and the smart
            // constructors have already folded the ones with literal
            // arguments. What reaches here with a constant expansion is an
            // argument that is symbolic but bounded, and the same reasoning
            // applies.
            if inner.iter().all(|monomial| monomial.factors().is_empty()) {
                out.push(Monomial::constant());
                return Ok(());
            }
            let key = CanonicalKey::new(arg.clone());
            let atom = match kind {
                TransKind::Pow => Atom::Exp {
                    base: *base,
                    arg: key,
                },
                TransKind::Log => Atom::Log { arg: key },
            };
            let mut monomial = Monomial::constant();
            monomial.multiply(atom, 1);
            out.push(monomial);
        }
    }

    if out.len() > budget.monomials() {
        return Err(UnknownReason::ExpansionBudget {
            budget: budget.monomials(),
        });
    }
    Ok(())
}

/// Every product of one monomial from each side.
fn distribute(
    left: &[Monomial],
    right: &[Monomial],
    budget: ExpansionBudget,
) -> Result<Expanded, UnknownReason> {
    // Checked before the work rather than after it: the product of the two
    // lengths is what the allocation will be, and it is known now.
    if left.len().saturating_mul(right.len()) > budget.monomials() {
        return Err(UnknownReason::ExpansionBudget {
            budget: budget.monomials(),
        });
    }

    let mut out = Vec::with_capacity(left.len() * right.len());
    for here in left {
        for there in right {
            let mut product = here.clone();
            product.absorb(there);
            out.push(product);
        }
    }
    Ok(out)
}
