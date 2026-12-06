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
///
/// # Logarithms are normalised, not refused
///
/// A monomial is compared componentwise over atoms treated as **independent**,
/// and `log(n * m)` is not independent of `log n` - it is `log n + log m`, so
/// it dominates. Comparing the two as distinct atoms would return
/// incomparable, a false claim rather than a missing one.
///
/// So rather than refuse a compound argument, [`push_logarithm`] rewrites it
/// until every [`Atom::Log`] this crate builds has a bare variable inside it.
/// The rewrites are identities, not approximations, bar one that is exact up
/// to the constant factor this comparator already discards:
///
/// | argument | becomes | why |
/// |---|---|---|
/// | `log(a * b)` | `log a + log b` | the defining identity |
/// | `log(a + b)` | `max(log a, log b)` | `log` is monotone, so this is `log(max(a, b))` to within `log 2` |
/// | `log(b ^ x)` | `x` | `x * log b`, and `log b` is a constant |
/// | `log(log x)` | an atom, refused later | see [`UnknownReason::NestedLogarithm`] |
///
/// The first two land on the same thing, because a sum and a maximum are the
/// same class: both contribute the union of the operands' logarithms.
///
/// The last row is the one exception to the invariant, and it is deliberate.
/// Refusing here would throw before any comparison, and a bound carrying a
/// term nothing needed would refuse on it - the property
/// [`crate::domination`] keeps by holding a reason rather than raising it. So
/// a nested logarithm becomes an atom like any other and
/// [`crate::Monomial::compare`] refuses on it only if the answer turns on it.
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
            match kind {
                // Normalised rather than taken as an atom whole. See
                // [`Expanded`] for the identities and why they are needed.
                TransKind::Log => push_logarithm(arg, out, budget)?,
                TransKind::Pow => {
                    let mut monomial = Monomial::constant();
                    monomial.multiply(
                        Atom::Exp {
                            base: *base,
                            arg: CanonicalKey::new(arg.clone()),
                        },
                        1,
                    );
                    out.push(monomial);
                }
            }
        }
    }

    if out.len() > budget.monomials() {
        return Err(UnknownReason::ExpansionBudget {
            budget: budget.monomials(),
        });
    }
    Ok(())
}

/// Appends the monomials of `log(arg)` to `out`.
///
/// Every [`Atom::Log`] this function builds has a bare [`BoundKind::Var`]
/// inside it - which is the invariant the componentwise comparison in
/// [`crate::Monomial::compare`] needs, and the reason this walk exists - with
/// the single exception of a nested logarithm, which is carried as an atom and
/// refused by the comparison if it matters. The rewrites are tabulated on
/// [`Expanded`].
///
/// Recursion descends the argument, so it is bounded by the same
/// `landav_bound::MAX_DEPTH` that bounds [`push_monomials`].
fn push_logarithm(
    arg: &Bound,
    out: &mut Expanded,
    budget: ExpansionBudget,
) -> Result<(), UnknownReason> {
    // Checked on the way down as well as on the way out: a logarithm of a
    // wide product pushes one monomial per factor, and the recursion would
    // otherwise only notice after allocating all of them.
    if out.len() > budget.monomials() {
        return Err(UnknownReason::ExpansionBudget {
            budget: budget.monomials(),
        });
    }

    // The same fold [`push_monomials`] applies to a transcendental over a
    // constant-class argument, applied again at every level of the descent.
    //
    // It is needed here and not only at the top because `log(a * b) = log a +
    // log b` is false at `a = 0`: the left is `log 0`, which this algebra
    // clamps to zero, and the right is `log b`. `Bound::prod` does not fold
    // `0 * n` - at `n = omega` the product is `omega` - so `log(0 * n + m)`
    // reaches this walk with a factor that contributes nothing, and without
    // this check it would contribute a `log n` the bound does not have.
    let inner = expand(arg, budget)?;
    if inner.iter().all(|monomial| monomial.factors().is_empty()) {
        out.push(Monomial::constant());
        return Ok(());
    }

    match arg.kind() {
        // `log(a * b) = log a + log b`, and `log(a + b)` is `log(max(a, b))`
        // to within `log 2`, which is `max(log a, log b)`. A sum and a maximum
        // are the same class, so both cases are the union of the operands'
        // logarithms and neither needs to know which it was.
        BoundKind::Sum(terms) | BoundKind::Prod(terms) => {
            for term in terms.as_slice() {
                push_logarithm(term, out, budget)?;
            }
        }
        BoundKind::Max(terms) => {
            for term in terms.as_slice() {
                push_logarithm(term, out, budget)?;
            }
        }
        // `log(b ^ x) = x * log b`, and `log b` is a constant this comparator
        // discards. So the exponent is the whole answer, and `log(2^n)`
        // expands exactly as `n` does - which is also why this arm recurses
        // into [`push_monomials`] and not back into this one.
        BoundKind::Trans {
            kind: TransKind::Pow,
            arg: exponent,
            ..
        } => push_monomials(exponent, out, budget)?,
        // Kept whole, as `log(log x)`, rather than refused here. This is the
        // one argument shape that reaches a monomial without a bare variable
        // inside it, and `Monomial::refusal` is where it is answered - late,
        // so that a term the comparison does not need cannot sink it.
        BoundKind::Trans {
            kind: TransKind::Log,
            ..
        } => {
            let mut monomial = Monomial::constant();
            monomial.multiply(
                Atom::Log {
                    arg: CanonicalKey::new(arg.clone()),
                },
                1,
            );
            out.push(monomial);
        }
        // `log` of a magnitude is a magnitude. Reached through a product such
        // as `log(3 * n)`, whose constant factor contributes this; the
        // enclosing comparison drops it, because a constant monomial is
        // dominated by any other.
        BoundKind::Const(_) => out.push(Monomial::constant()),
        BoundKind::Var(_) => {
            let mut monomial = Monomial::constant();
            monomial.multiply(
                Atom::Log {
                    arg: CanonicalKey::new(arg.clone()),
                },
                1,
            );
            out.push(monomial);
        }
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
