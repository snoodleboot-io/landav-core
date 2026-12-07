//! Stage 0 - expanding a [`Bound`] into the monomials a comparison is defined
//! over.

use landav_bound::{Base, Bound, BoundKind, Nat, TransKind};

use crate::atom::Atom;
use crate::canonical_key::CanonicalKey;
use crate::expansion_budget::ExpansionBudget;
use crate::growth::{Growth, growth};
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
            // A transcendental over something that does not grow is itself a
            // constant: `2^3` and `log(7)` are both magnitudes, and the smart
            // constructors have already folded the ones with literal
            // arguments. What reaches here bounded is an argument that is
            // symbolic but does not grow, and the same reasoning applies.
            //
            // `pow` and `log` part company on a *zero* argument, which is why
            // `growth` answers three ways and not two: `b^0` is 1, the
            // constant class, while `log(0)` is `ceil(log_b(max(1, 0)))` = 0,
            // the zero class. Reading both as constant let `log(0 * n) * m`
            // expand as `Theta(m)` when it is identically zero. `LAN-142`.
            match (kind, growth(arg)) {
                (TransKind::Pow, inner) if inner.is_bounded() => {
                    out.push(Monomial::constant());
                    return Ok(());
                }
                (TransKind::Log, Growth::Zero) => return Ok(()),
                (TransKind::Log, Growth::Bounded) => {
                    out.push(Monomial::constant());
                    return Ok(());
                }
                _ => {}
            }
            match kind {
                // Normalised rather than taken as an atom whole. See
                // [`Expanded`] for the identities and why they are needed.
                TransKind::Log => push_logarithm(arg, out, budget)?,
                // An exponential of a logarithm is not exponential at all,
                // and taking it as an `Atom::Exp` puts it in the wrong
                // stratum. `LAN-138`.
                TransKind::Pow => push_power(*base, arg, out, budget)?,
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

/// Appends the monomials of `base ^ arg` to `out`.
///
/// # Why an exponential of a logarithm is handled here
///
/// `b^(log_c x)` is `x^(ln b / ln c)` - a *power* of `x`, not an exponential -
/// so taking it as an [`Atom::Exp`] puts it in the exponential stratum and
/// [`crate::Monomial::compare`] then separates it from every polynomial on
/// the strength of that stratum alone. `2^(log_2 n)` would be reported as
/// dominating `n`, when `landav_bound::Bound::log` is
/// `ceil(log_b(max(1, x)))` and so `2^(ceil(log_2 n))` lies in `[n, 2n)` and
/// is exactly `Theta(n)`.
///
/// The ratio `ln b / ln c` is an integer exactly when `b` is a power of `c`,
/// and only then is the result representable: `4^(log_2 n)` is `n^2`, while
/// `2^(log_4 n)` is `sqrt(n)` and this algebra has no fractional exponents.
/// So a power of the base is rewritten and anything else refuses.
///
/// # The exponent is also broken up
///
/// `b^(x + y)` is `b^x * b^y` and `b^max(x, y)` is `max(b^x, b^y)`, both
/// exactly. They are applied here for the same reason the logarithm rewrite
/// is: without them a logarithm buried in a sum never reaches the rewrite, so
/// `2^(log n + log m)` - which is `n * m` - would sit in the exponential
/// stratum and be reported as dominating `n^2`.
///
/// They also keep an exponential sum honest in the ordinary case:
/// `2^(n + m)` becomes `2^n * 2^m`, a monomial with two exponential factors
/// over different arguments, which [`crate::Monomial::compare`] refuses
/// rather than guessing.
fn push_power(
    base: Base,
    arg: &Bound,
    out: &mut Expanded,
    budget: ExpansionBudget,
) -> Result<(), UnknownReason> {
    // `b^c` is a magnitude, and `b^0` is 1: either way `Theta(1)`.
    //
    // The caller folds a constant-class argument before calling here, but
    // this function recurses through `Sum` and `Max` and so reaches terms the
    // caller never saw. `2^(log n + 5)` is the shape that needs it: without
    // this arm the `5` becomes an `Atom::Exp` over a constant, which sits in
    // the exponential stratum, and the whole monomial - really `Theta(n)` -
    // is then separated from every polynomial by the stratum test alone.
    //
    // Classified rather than expanded, because expanding here would cost a
    // pass per level of nesting on top of the caller's own and a refusal has
    // to stay cheap. `LAN-139`.
    if growth(arg).is_bounded() {
        out.push(Monomial::constant());
        return Ok(());
    }

    // `b^(x + y) = b^x * b^y`.
    if let BoundKind::Sum(terms) = arg.kind() {
        let mut product = vec![Monomial::constant()];
        for term in terms.as_slice() {
            let mut factor = Vec::new();
            push_power(base, term, &mut factor, budget)?;
            // An exponential is never the zero class: `b^0` is 1, not 0.
            // `or_one` holds that invariant at the one place where losing it
            // is fatal - an empty factor makes `distribute` return nothing,
            // which annihilates every other term of the sum and reports the
            // whole bound as costing nothing. That is what `2^(log(0*n) + m)`
            // did: it is exactly `2^m`, and a declared `O(1)` passed against
            // it. The arms above now each contribute at least one monomial,
            // so this is a guard rather than the fix, and it is here because
            // this is where the damage would be done.
            product = distribute(&product, &or_one(factor), budget)?;
        }
        out.extend(product);
        return Ok(());
    }

    // `b^max(x, y) = max(b^x, b^y)`, and a maximum is the union.
    if let BoundKind::Max(terms) = arg.kind() {
        for term in terms.as_slice() {
            push_power(base, term, out, budget)?;
        }
        return Ok(());
    }

    if let BoundKind::Trans {
        kind: TransKind::Log,
        base: inner_base,
        arg: logged,
    } = arg.kind()
    {
        let Some(exponent) = exponent_of(*inner_base, base) else {
            return Err(UnknownReason::FractionalPower);
        };
        // `b^(log_c x)` with `b = c^k` is `x^k`, so the answer is the
        // logarithm's own argument, expanded and raised to `k`.
        let mut product = vec![Monomial::constant()];
        // `or_one` for the same reason as above: `log(0 * n)` is `0` and
        // `b^0` is 1, so a zero-class argument is a constant here, not an
        // absence.
        let factor = or_one(expand(logged, budget)?);
        // `distribute` adds exponents, so `exponent` passes of it multiply
        // every exponent in `factor` by `exponent`. `Monomial::multiply`
        // saturates, and two *different* growth classes that both saturate
        // compare `Equal` - a decided wrong answer, and the only way this
        // crate can call two unequal classes the same. Nesting is what
        // reaches it: each `b^(log_c x)` level multiplies by up to 31, so
        // thirteen levels of `2^31^(log_2 ...)` passes `u64::MAX`.
        let ceiling = u64::MAX / u64::from(exponent);
        if factor
            .iter()
            .any(|monomial| monomial.factors().values().any(|degree| *degree > ceiling))
        {
            return Err(UnknownReason::MonomialDegreeOverflow);
        }
        for _ in 0..exponent {
            product = distribute(&product, &factor, budget)?;
        }
        out.extend(product);
        return Ok(());
    }

    // The rewrites above turn an exponent that *contains* a logarithm into a
    // power. What reaches here still carrying one is a shape none of them
    // cover - `b^(3 * log n)` is the simplest, because a constant factor
    // makes the exponent a `Prod` and only `Sum` and `Max` are broken up.
    // Building an `Atom::Exp` over it puts a polynomial quantity in the
    // exponential stratum, where the stratum test alone separates it from
    // every polynomial: `2^(3 * log n)` is `Theta(n^3)` and was reported as
    // dominating `n^5`.
    //
    // A refusal is the sound answer available here. The rewrite that would
    // decide it is `b^(c * x) = (b^c)^x`, which needs `b^c` to be a `Base`
    // and `c` to be bounded; it belongs with the rest of the normalisation,
    // not bolted onto the guard that stops the wrong answer. `LAN-138`.
    if contains_logarithm(arg) {
        return Err(UnknownReason::UnnormalisedLogarithmInExponent);
    }

    let mut monomial = Monomial::constant();
    monomial.multiply(
        Atom::Exp {
            base,
            arg: CanonicalKey::new(arg.clone()),
        },
        1,
    );
    out.push(monomial);
    Ok(())
}

/// `monomials`, or the constant class if it is the zero class.
///
/// Only ever applied to an exponent's contribution, where the zero class is
/// not a possible answer: `b^0` is 1.
fn or_one(monomials: Expanded) -> Expanded {
    if monomials.is_empty() {
        return vec![Monomial::constant()];
    }
    monomials
}

/// `bound`, which must be a logarithm, rewritten by `log(b^x) = x` where that
/// identity reaches - returning the bound the logarithm *is*.
///
/// Applied at any depth of a nest of logarithms and not only one level in,
/// because the depth of a surviving nest is read as a growth rate by
/// [`crate::Rate`] and a nest that has not been cancelled all the way down
/// reports a rate it does not have. `log(log(log(2^n)))` is `log(log n)`:
/// counted syntactically it is three logarithms deep, and it grows like two.
/// A monomial carrying it was reported as incomparable to `log(log n)` when it
/// is exactly `k` times it. `LAN-140`.
///
/// `None` when the identity reaches nothing, which is the ordinary case:
/// `log(log n)` really is two deep.
fn cancel_log_of_power(bound: &Bound) -> Option<Bound> {
    let BoundKind::Trans {
        kind: TransKind::Log,
        base,
        arg,
    } = bound.kind()
    else {
        return None;
    };

    // `log(b^x) = x * log b`, and `log b` is a constant this comparator
    // discards.
    if let BoundKind::Trans {
        kind: TransKind::Pow,
        arg: exponent,
        ..
    } = arg.kind()
    {
        return Some(exponent.clone());
    }

    // Nothing cancels at this level. If something cancels further down, this
    // logarithm is a logarithm of whatever that left behind.
    Some(Bound::log(*base, cancel_log_of_power(arg)?))
}

/// Whether `bound` has a `log` anywhere inside it.
///
/// Bounded by `landav_bound::MAX_DEPTH`, which every `Bound` carries a
/// constructor-computed depth against.
fn contains_logarithm(bound: &Bound) -> bool {
    match bound.kind() {
        BoundKind::Const(_) | BoundKind::Var(_) => false,
        BoundKind::Sum(terms) | BoundKind::Prod(terms) => {
            terms.as_slice().iter().any(contains_logarithm)
        }
        BoundKind::Max(terms) => terms.as_slice().iter().any(contains_logarithm),
        BoundKind::Trans {
            kind: TransKind::Log,
            ..
        } => true,
        BoundKind::Trans {
            kind: TransKind::Pow,
            arg,
            ..
        } => contains_logarithm(arg),
    }
}

/// `k` such that `root^k == power`, if there is one.
///
/// Both are at least two, so the loop at least doubles each time and cannot
/// run longer than the width of a `u32`.
fn exponent_of(root: Base, power: Base) -> Option<u32> {
    let root = u64::from(root.get());
    let target = u64::from(power.get());
    let mut reached = root;
    let mut exponent = 1;
    while reached < target {
        reached = reached.checked_mul(root)?;
        exponent += 1;
    }
    (reached == target).then_some(exponent)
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

    // The same fold [`push_monomials`] applies, re-applied at every level of
    // the descent.
    //
    // It is needed here and not only at the top because `log(a * b) = log a +
    // log b` is false at `a = 0`: the left is `log 0`, which this algebra
    // clamps to zero, and the right is `log b`. `Bound::prod` does not fold
    // `0 * n` - at `n = omega` the product is `omega` - so `log(0 * n + m)`
    // reaches this walk with a factor that contributes nothing, and without
    // this check it would contribute a `log n` the bound does not have.
    //
    // A zero argument contributes nothing rather than a constant, because
    // `log(0)` is 0 and not a magnitude. `LAN-142`.
    match growth(arg) {
        Growth::Zero => return Ok(()),
        Growth::Bounded => {
            out.push(Monomial::constant());
            return Ok(());
        }
        Growth::Grows => {}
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
            // `log(log(b^y))` is `log(y)`, because the inner logarithm is not
            // a logarithm at all when its argument is a power:
            // `log(b^y) = y * log b` and `log b` is a constant this
            // comparator discards.
            //
            // Normalising here rather than letting the nested atom stand is
            // not a refinement, it is a soundness fix. The atom's stratum is a
            // *guess* - `Atom::Log` is `Polylog` whatever is inside it - and
            // `Monomial::compare` decides on the stratum before it consults
            // `Monomial::refusal`, so the guess is acted on. That made
            // `log(log(2^(2^(n^2))))`, which is exactly `n^2`, come back as
            // dominated by a declared `n`. `LAN-141`.
            if let Some(reduced) = cancel_log_of_power(arg) {
                return push_logarithm(&reduced, out, budget);
            }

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
