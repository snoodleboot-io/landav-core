//! Whether a monomial lies under the *maximum* of others, by convex-hull
//! containment of exponent vectors. `LAN-137`.
//!
//! # The question
//!
//! A side's growth is the maximum of its monomials, and a monomial can lie
//! under that maximum without lying under any one member:
//! `n*m <= max(n, m)^2 = max(n^2, m^2)`, while `n^2` and `m^2` are each
//! componentwise mixed against `n*m`. [`crate::domination`] asks each member
//! first; this is what it asks when none of them covers the term alone.
//!
//! # Why containment is a proof
//!
//! Read every [`crate::Atom`] of the monomials involved as a coordinate. If
//! there are weights `lambda_i >= 0` summing to one with
//!
//! ```text
//! v_a <= sum_i lambda_i * u_(i,a)        for every atom a
//! ```
//!
//! then, wherever every atom is at least `1`,
//!
//! ```text
//! prod_a a^(v_a) <= prod_a a^(sum_i lambda_i u_(i,a))
//!                 = prod_i (prod_a a^(u_(i,a)))^(lambda_i)
//!                 <= max_i prod_a a^(u_(i,a))
//! ```
//!
//! The first step needs `a >= 1`; the second regroups; the third is the
//! weighted geometric mean never exceeding the maximum. So `v` is under the
//! maximum pointwise, with constant one, which is stronger than the
//! `Theta`-domination this crate decides.
//!
//! Every atom is eventually at least `1`: a variable grows, `log^d v` does
//! once `v` is past a tower of `e`s, and `b^x` with `b >= 2` - which
//! [`landav_bound::Base`] guarantees - is never below it. Nothing in the
//! argument depends on which kind of atom a coordinate is, so none is
//! excluded.
//!
//! # When failing to contain is a proof too
//!
//! In general it is not: with logarithms the atoms are not independent -
//! `log n` and `n` move together - so an exponent vector outside the hull can
//! still be under the maximum (`n * log n` against `max(n^2, log^9 n)`).
//! The caller then needs [`crate::monomial::Monomial::escapes`] to call the
//! term uncovered, and refuses otherwise.
//!
//! For **pure polynomials** against **exactly two** monomials it is. Every
//! atom is a variable `x_j`, so put `x_j = s^(t_j)` with `t_j >= 0` and let
//! `s` grow: a monomial becomes `s^(<v, t>)`. Containment is a linear program,
//! and when it is infeasible Farkas' lemma gives a `t >= 0` with
//! `<v, t> > max_i <u_i, t>` - a direction in which the term outgrows both
//! members, so outgrows their maximum. The inequality is strict, so `t` can
//! be nudged until every coordinate is positive: the witness has every
//! variable growing, not some held still. With two members the interval below
//! *is* that program, exactly, so an empty interval is the infeasibility.
//! [`escapes_the_pair`] is that rule and nothing wider.
//!
//! # Two members at a time
//!
//! The feasibility question is a linear program. With two members it has one
//! unknown, `lambda` in `[0, 1]`, and each atom bounds it from one side:
//!
//! ```text
//! lambda * (u1_a - u2_a) >= v_a - u2_a
//! ```
//!
//! so intersecting those intervals over the rationals decides it exactly, with
//! no simplex and no floating point. `max(a, b)` is what code produces and the
//! common case by far. With more members every pair is tried, which is sound
//! and incomplete - `n*m*k` under `max(n^3, m^3, k^3)` needs all three - and a
//! term that no pair covers is left to refuse, as it did before.

use std::cmp::Ordering;
use std::collections::BTreeSet;

use crate::atom::Atom;
use crate::monomial::Monomial;

/// Whether `this` lies under the maximum of `those`, by a proof that uses at
/// most two of them.
///
/// `false` is "not shown", never "not covered".
#[must_use]
pub fn under_the_maximum(this: &Monomial, those: &[Monomial]) -> bool {
    those.iter().enumerate().any(|(i, first)| {
        those[i..]
            .iter()
            .any(|second| under_the_pair(this, first, second) == Some(true))
    })
}

/// Whether `this` provably outgrows the maximum of `those`, by the
/// polynomial duality argument above.
///
/// Only for a term and two members that are all products of variables, and
/// only on an exact answer: an exponent too large to compute with is "not
/// shown", never "escapes". `false` is a refusal, not a claim of coverage.
#[must_use]
pub fn escapes_the_pair(this: &Monomial, those: &[Monomial]) -> bool {
    let [first, second] = those else {
        return false;
    };
    let polynomial = |m: &Monomial| m.factors().keys().all(|atom| matches!(atom, Atom::Var(_)));
    polynomial(this)
        && polynomial(first)
        && polynomial(second)
        && under_the_pair(this, first, second) == Some(false)
}

/// Whether some `lambda` in `[0, 1]` puts `this` under
/// `lambda * first + (1 - lambda) * second`, atom by atom: `Some` with the
/// exact answer, or `None` when an exponent is too large to compute with.
///
/// `first == second` is the componentwise test, which is how a single member
/// is asked.
fn under_the_pair(this: &Monomial, first: &Monomial, second: &Monomial) -> Option<bool> {
    let atoms: BTreeSet<&Atom> = this
        .factors()
        .keys()
        .chain(first.factors().keys())
        .chain(second.factors().keys())
        .collect();

    let mut low = Fraction::ZERO;
    let mut high = Fraction::ONE;
    let mut infeasible = false;
    for atom in atoms {
        let exponent = |m: &Monomial| u32::try_from(m.factors().get(atom).copied().unwrap_or(0));
        // An exponent past `u32` is not shown covered rather than computed
        // with: below it every cross-product in `Fraction` fits `i128` with
        // room to spare, so no comparison below can overflow.
        let (Ok(v), Ok(u1), Ok(u2)) = (exponent(this), exponent(first), exponent(second)) else {
            return None;
        };
        let (v, u1, u2) = (i128::from(v), i128::from(u1), i128::from(u2));
        // lambda * slope >= need
        let slope = u1 - u2;
        let need = v - u2;
        match slope.cmp(&0) {
            Ordering::Greater => low = low.max(Fraction::new(need, slope)),
            // Dividing by a negative turns the bound over: lambda <= need / slope.
            Ordering::Less => high = high.min(Fraction::new(-need, -slope)),
            Ordering::Equal if need > 0 => infeasible = true,
            Ordering::Equal => {}
        }
        infeasible |= low.exceeds(high);
    }
    // Read only after every atom, so that one too large to compute with is
    // `None` wherever it sits rather than hidden behind an earlier `false`.
    Some(!infeasible)
}

/// A rational `numerator / denominator`, with a positive denominator.
///
/// Built only from differences of exponents below `2^32`, so both parts are
/// below `2^33` in magnitude and a cross-product is below `2^66`: plain `i128`
/// arithmetic, which [`under_the_pair`] guarantees by refusing larger ones.
#[derive(Debug, Clone, Copy)]
struct Fraction {
    numerator: i128,
    denominator: i128,
}

impl Fraction {
    const ZERO: Self = Self {
        numerator: 0,
        denominator: 1,
    };
    const ONE: Self = Self {
        numerator: 1,
        denominator: 1,
    };

    /// Only ever called with a positive `denominator`.
    const fn new(numerator: i128, denominator: i128) -> Self {
        Self {
            numerator,
            denominator,
        }
    }

    /// `self > other`. Denominators are positive, so cross-multiplying
    /// keeps the order.
    const fn exceeds(self, other: Self) -> bool {
        self.numerator * other.denominator > other.numerator * self.denominator
    }

    fn max(self, other: Self) -> Self {
        if other.exceeds(self) { other } else { self }
    }

    fn min(self, other: Self) -> Self {
        if self.exceeds(other) { other } else { self }
    }
}

#[cfg(test)]
mod tests {
    use landav_bound::VarId;

    use super::{escapes_the_pair, under_the_maximum, under_the_pair};
    use crate::atom::Atom;
    use crate::monomial::Monomial;

    /// A monomial from `(variable, exponent)` pairs.
    fn mono(powers: &[(&str, u64)]) -> Monomial {
        let mut monomial = Monomial::constant();
        for (name, times) in powers {
            monomial.multiply(Atom::Var(VarId::new(*name)), *times);
        }
        monomial
    }

    fn log(name: &str, times: u64) -> Monomial {
        let mut monomial = Monomial::constant();
        monomial.multiply(Atom::log(1, VarId::new(name)), times);
        monomial
    }

    #[test]
    fn the_ticket_case_is_under_the_maximum() {
        let nm = mono(&[("n", 1), ("m", 1)]);
        let squares = [mono(&[("n", 2)]), mono(&[("m", 2)])];
        assert!(under_the_maximum(&nm, &squares));
        assert!(!escapes_the_pair(&nm, &squares));
    }

    #[test]
    fn an_exact_midpoint_is_contained() {
        // lambda = 1/2 exactly, on both sides of the interval.
        let target = mono(&[("n", 2), ("m", 1)]);
        let members = [mono(&[("n", 3)]), mono(&[("n", 1), ("m", 2)])];
        assert_eq!(
            under_the_pair(&target, &members[0], &members[1]),
            Some(true)
        );
        let target = mono(&[("n", 2), ("m", 2)]);
        let members = [mono(&[("n", 3), ("m", 1)]), mono(&[("n", 1), ("m", 3)])];
        assert_eq!(
            under_the_pair(&target, &members[0], &members[1]),
            Some(true)
        );
    }

    #[test]
    fn just_past_the_hull_escapes_a_pair_of_polynomials() {
        // `n^2 * m^2` against `max(n^3, m^3)`: n needs lambda >= 2/3 and m
        // needs lambda <= 1/3. Along n = m = s it is s^4 against s^3.
        let target = mono(&[("n", 2), ("m", 2)]);
        let members = [mono(&[("n", 3)]), mono(&[("m", 3)])];
        assert!(!under_the_maximum(&target, &members));
        assert!(escapes_the_pair(&target, &members));
    }

    #[test]
    fn a_variable_neither_member_mentions_escapes() {
        let target = mono(&[("n", 1), ("k", 1)]);
        let members = [mono(&[("n", 2)]), mono(&[("m", 2)])];
        assert!(escapes_the_pair(&target, &members));
    }

    /// Logarithms move with their variable, so an exponent vector outside the
    /// hull proves nothing: `n * log n` is under `max(n^2, log^9 n)`.
    #[test]
    fn failing_to_contain_a_logarithm_is_not_an_escape() {
        let mut target = mono(&[("n", 1)]);
        target.absorb(&log("n", 1));
        let members = [mono(&[("n", 2)]), log("n", 9)];
        assert!(!escapes_the_pair(&target, &members));
    }

    /// Containment with logarithms is still a proof of coverage.
    #[test]
    fn logarithms_under_a_maximum_are_contained() {
        let mut target = log("n", 1);
        target.absorb(&log("m", 1));
        let members = [log("n", 2), log("m", 2)];
        assert!(under_the_maximum(&target, &members));
    }

    /// Three members can need all three, and pairs are all this tries: a
    /// term it cannot show covered is left to refuse, never to escape.
    #[test]
    fn three_members_are_neither_contained_by_a_pair_nor_escaped() {
        let target = mono(&[("n", 1), ("m", 1), ("k", 1)]);
        let members = [mono(&[("n", 3)]), mono(&[("m", 3)]), mono(&[("k", 3)])];
        assert!(!under_the_maximum(&target, &members));
        assert!(!escapes_the_pair(&target, &members));
    }

    /// An exponent too large to compute with is "not shown" both ways, even
    /// when it sits after an atom that already made the pair infeasible.
    #[test]
    fn an_exponent_past_u32_is_not_shown_either_way() {
        let target = mono(&[("a", 5), ("z", u64::MAX)]);
        let members = [mono(&[("a", 1)]), mono(&[("b", 1)])];
        assert_eq!(under_the_pair(&target, &members[0], &members[1]), None);
        assert!(!escapes_the_pair(&target, &members));
        assert!(!under_the_maximum(&target, &members));
    }
}
