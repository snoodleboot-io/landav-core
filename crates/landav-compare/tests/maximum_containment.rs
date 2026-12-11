//! `LAN-137`: **a term under the maximum of the other side is covered, even
//! when no single term of that side covers it.**
//!
//! `n*m <= max(n, m)^2 = max(n^2, m^2)`. Before this, the comparator asked
//! each member alone, found neither covered `n*m`, and either called the pair
//! `Incomparable` - a proved negative, which the CLI reports as a violated
//! contract - or, after the soundness repair in `20094dd`, refused. Both were
//! wrong answers to a question with a right one.

use landav_bound::{Base, Bound};
use landav_compare::{Comparison, UnknownReason, compare};

fn v(name: &str) -> Bound {
    Bound::var(name)
}

/// `x^k` as a product, which is how a derived bound spells it.
fn pow(x: &Bound, k: usize) -> Bound {
    Bound::prod(std::iter::repeat_n(x.clone(), k))
}

fn log(x: Bound) -> Bound {
    Bound::log(Base::TWO, x)
}

#[test]
fn n_times_m_is_under_the_maximum_of_the_squares() {
    let nm = Bound::prod([v("n"), v("m")]);
    let squares = Bound::max_of([pow(&v("n"), 2), pow(&v("m"), 2)]);
    assert_eq!(compare(&nm, &squares), Comparison::DominatedBy);
    assert_eq!(compare(&squares, &nm), Comparison::Dominates);
}

/// A sum is the same class as a maximum, so the containment reaches it too.
#[test]
fn a_sum_of_the_arms_covers_it_as_well() {
    let nm = Bound::prod([v("n"), v("m")]);
    let sum = Bound::sum([pow(&v("n"), 2), pow(&v("m"), 2)]);
    assert_eq!(compare(&nm, &sum), Comparison::DominatedBy);
}

/// The ticket's second reproducer: the same question one level up, reached
/// through the exponent comparison.
#[test]
fn the_exponential_of_it_is_decided_too() {
    let nm = Bound::prod([v("n"), v("m")]);
    let squares = Bound::max_of([pow(&v("n"), 2), pow(&v("m"), 2)]);
    let verdict = compare(&Bound::pow(Base::TWO, nm), &Bound::pow(Base::TWO, squares));
    // `2^max(a, b)` is `max(2^a, 2^b)`, and `2^(nm)` is under it for the same
    // reason. Whatever route the exponent path takes, it must not call this a
    // violation.
    assert!(
        !matches!(verdict, Comparison::Incomparable(_) | Comparison::Dominates),
        "{verdict:?}"
    );
}

#[test]
fn exact_convex_combinations_are_covered() {
    let (n, m) = (v("n"), v("m"));
    // lambda = 1/2.
    let target = Bound::prod([pow(&n, 2), m.clone()]);
    let side = Bound::max_of([pow(&n, 3), Bound::prod([n.clone(), pow(&m, 2)])]);
    assert_eq!(compare(&target, &side), Comparison::DominatedBy);

    let target = Bound::prod([pow(&n, 2), pow(&m, 2)]);
    let side = Bound::max_of([
        Bound::prod([pow(&n, 3), m.clone()]),
        Bound::prod([n.clone(), pow(&m, 3)]),
    ]);
    assert_eq!(compare(&target, &side), Comparison::DominatedBy);
}

/// Just outside the hull of two polynomials is a proof of the opposite, and
/// it is published: `n^2 m^2` is `s^4` along `n = m = s`, against `s^3`.
#[test]
fn just_outside_the_hull_is_incomparable_with_a_witness() {
    let (n, m) = (v("n"), v("m"));
    let target = Bound::prod([pow(&n, 2), pow(&m, 2)]);
    let side = Bound::max_of([pow(&n, 3), pow(&m, 3)]);
    // Each side has a term the other does not cover: `n^3` is not under
    // `n^2 m^2` either (hold `m` fixed).
    assert!(
        matches!(compare(&target, &side), Comparison::Incomparable(_)),
        "{:?}",
        compare(&target, &side)
    );
}

/// What the single-variable witness proved before still decides.
#[test]
fn a_larger_power_in_one_variable_is_still_incomparable() {
    let squares = Bound::max_of([pow(&v("n"), 2), pow(&v("m"), 2)]);
    assert!(matches!(
        compare(&pow(&v("n"), 3), &squares),
        Comparison::Incomparable(_)
    ));
}

#[test]
fn logarithms_under_a_maximum_are_covered() {
    let target = Bound::prod([log(v("n")), log(v("m"))]);
    let side = Bound::max_of([pow(&log(v("n")), 2), pow(&log(v("m")), 2)]);
    assert_eq!(compare(&target, &side), Comparison::DominatedBy);
}

/// The containment uses pairs. Three arms can need all three at once, and
/// that case keeps refusing - never deciding either way.
#[test]
fn three_arms_needed_together_still_refuse() {
    let target = Bound::prod([v("n"), v("m"), v("k")]);
    let side = Bound::max_of([pow(&v("n"), 3), pow(&v("m"), 3), pow(&v("k"), 3)]);
    assert_eq!(
        compare(&target, &side),
        Comparison::Unknown(UnknownReason::MaybeUnderTheMaximum)
    );
}
