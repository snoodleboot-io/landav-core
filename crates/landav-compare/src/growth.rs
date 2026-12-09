//! [`Growth`] - whether a bound is zero, bounded, or grows.

use landav_bound::{Bound, BoundKind, Nat, TransKind};

/// How a bound behaves as its variables grow, to the precision expansion
/// needs.
///
/// # Why this is not just `expand(bound).is_empty()`
///
/// [`crate::expansion`] asks this question twice - once before taking a
/// transcendental as an atom, and again at every level of a logarithm's
/// descent - and it used to answer it by expanding the argument and looking at
/// the result. That is the same question, but it pays for a full expansion to
/// learn one trit, and expansion is the expensive stage: a `pow` of a `log`
/// expanded its argument once for the caller's fold and again for the rewrite,
/// so the cost doubled per level of nesting and a bound forty levels deep hung
/// the CLI. `LAN-139`.
///
/// This walk is linear in the size of the bound and allocates nothing.
///
/// # Why zero is a separate answer from bounded
///
/// They differ under a logarithm. `log` here is `ceil(log_b(max(1, x)))`, so
/// `log(0)` is **0** - the zero class, "proved to cost nothing" - while
/// `log(c)` for a constant `c` is a magnitude, the constant class. Collapsing
/// the two made `log(0 * n) * m` expand as `Theta(m)` when it is identically
/// zero, so a declared bound that cost nothing covered a derived `m`.
/// `LAN-142`.
///
/// Under a power they agree, and that is also worth stating: `b^0` is 1 and
/// `b^c` is a magnitude, so an exponential is never the zero class.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Growth {
    /// Identically zero at every valuation.
    Zero,
    /// Bounded by a constant, but not zero. `omega` counts here: it is the top
    /// of the lattice rather than a magnitude, and a bound carrying it is
    /// settled before expansion runs.
    Bounded,
    /// Unbounded in at least one variable.
    Grows,
}

impl Growth {
    /// Whether this is the constant class or the zero class - that is, whether
    /// a transcendental over it is itself a constant.
    #[must_use]
    pub const fn is_bounded(self) -> bool {
        !matches!(self, Self::Grows)
    }
}

/// How `bound` grows.
///
/// Bounded by `landav_bound::MAX_DEPTH`, which every [`Bound`] carries a
/// constructor-computed depth against, so the depth of this walk is capped by
/// construction rather than by trust.
#[must_use]
pub fn growth(bound: &Bound) -> Growth {
    match bound.kind() {
        BoundKind::Const(Nat::Fin(0)) => Growth::Zero,
        BoundKind::Const(_) => Growth::Bounded,
        BoundKind::Var(_) => Growth::Grows,
        // A sum or a maximum is zero only if every term is, and grows if any
        // term does.
        BoundKind::Sum(terms) => join(terms.as_slice().iter().map(growth)),
        BoundKind::Max(terms) => join(terms.as_slice().iter().map(growth)),
        // A product is zero if *any* factor is. `Bound::prod` deliberately
        // does not fold `0 * n` - at `n = omega` the product is `omega` - so
        // this arm is the only thing that knows `0 * n` costs nothing.
        BoundKind::Prod(terms) => {
            let mut grows = false;
            for term in terms.as_slice() {
                match growth(term) {
                    Growth::Zero => return Growth::Zero,
                    Growth::Bounded => {}
                    Growth::Grows => grows = true,
                }
            }
            if grows {
                Growth::Grows
            } else {
                Growth::Bounded
            }
        }
        BoundKind::Trans { kind, arg, .. } => match (kind, growth(arg)) {
            // `b^0` is 1 and `b^c` is a magnitude: never zero, never growing.
            (TransKind::Pow, exponent) if exponent.is_bounded() => Growth::Bounded,
            // `log(0)` is 0, and `log(c)` is a magnitude.
            (TransKind::Log, Growth::Zero) => Growth::Zero,
            (TransKind::Log, Growth::Bounded) => Growth::Bounded,
            // A transcendental of something unbounded is unbounded, in both
            // directions: `log` grows without bound, slowly.
            _ => Growth::Grows,
        },
    }
}

/// The growth of a union of terms: zero only if all are, growing if any is.
fn join(terms: impl Iterator<Item = Growth>) -> Growth {
    let mut seen_bounded = false;
    for term in terms {
        match term {
            Growth::Grows => return Growth::Grows,
            Growth::Bounded => seen_bounded = true,
            Growth::Zero => {}
        }
    }
    if seen_bounded {
        Growth::Bounded
    } else {
        Growth::Zero
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]

    use landav_bound::{Base, Bound};

    use super::{Growth, growth};

    fn b(k: u32) -> Base {
        Base::new(k).unwrap()
    }

    #[test]
    fn a_product_with_a_zero_factor_costs_nothing() {
        // The shape `Bound::prod` keeps on purpose, and the reason this
        // distinction has to exist at all.
        assert_eq!(
            growth(&Bound::prod([Bound::constant(0), Bound::var("n")])),
            Growth::Zero
        );
    }

    #[test]
    fn a_logarithm_of_nothing_is_nothing_but_a_power_of_it_is_one() {
        let nothing = Bound::prod([Bound::constant(0), Bound::var("n")]);
        assert_eq!(growth(&Bound::log(b(2), nothing.clone())), Growth::Zero);
        assert_eq!(growth(&Bound::pow(b(2), nothing)), Growth::Bounded);
    }

    #[test]
    fn a_sum_grows_if_any_term_does_and_is_zero_only_if_all_are() {
        let nothing = Bound::prod([Bound::constant(0), Bound::var("n")]);
        assert_eq!(
            growth(&Bound::sum([nothing.clone(), Bound::var("m")])),
            Growth::Grows
        );
        assert_eq!(
            growth(&Bound::sum([nothing.clone(), nothing.clone()])),
            Growth::Zero
        );
        assert_eq!(
            growth(&Bound::sum([nothing, Bound::constant(3)])),
            Growth::Bounded
        );
    }

    #[test]
    fn omega_is_the_constant_class_here() {
        // Not a magnitude, but a bound carrying it never reaches expansion -
        // `compare` settles it first. Classified with the constants so that
        // this walk agrees with `push_monomials`, which pushes a constant
        // monomial for it.
        assert_eq!(growth(&Bound::omega()), Growth::Bounded);
    }

    #[test]
    fn a_logarithm_of_a_variable_grows() {
        assert_eq!(growth(&Bound::log(b(2), Bound::var("n"))), Growth::Grows);
    }
}
