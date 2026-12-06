//! LAN-19: the pairs an adversarial review of the exponential comparison
//! broke, kept as a regression table.
//!
//! Every case in [`the_review_table`] once returned a decided verdict where
//! the truth is incomparability, and nine of them returned `Dominates` with
//! `left_covers_right()` true - a **false pass** of a `@cost` contract, which
//! is the worst direction for this feature to be wrong in.
//!
//! The single mistake behind all of them: [`landav_compare::Comparison`]'s
//! `Dominates` means "covers and is not covered", and the rule read it as
//! "outgrows". `n + m` dominates `n` in the first sense while `(n+m)/n` tends
//! to 1 with `m` held fixed, so `2^(n+m)` against `3^n` is settled by the
//! bases after all.
//!
//! [`the_cases_the_review_confirmed_correct_still_decide`] is the other half
//! of the fix: the repair must not be a blanket refusal.


#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use landav_bound::{Base, Bound};
use landav_compare::compare;

fn b(k: u32) -> Base {
    Base::new(k).unwrap()
}

#[test]
fn the_review_table() {
    let n = Bound::var("n");
    let m = Bound::var("m");
    let npm = Bound::sum([n.clone(), m.clone()]);
    let p = |x: &Bound, k: usize| Bound::prod(std::iter::repeat_n(x.clone(), k));

    let cases: Vec<(&str, Bound, Bound)> = vec![
        // --- must NOT decide (the review's nine) ---
        ("2^(n+m) vs 3^n", Bound::pow(b(2), npm.clone()), Bound::pow(b(3), n.clone())),
        ("2^(n+m) vs 1000^n", Bound::pow(b(2), npm.clone()), Bound::pow(b(1000), n.clone())),
        ("2^(n+m) vs 4^n", Bound::pow(b(2), npm.clone()), Bound::pow(b(4), n.clone())),
        ("2^(n+m) vs (2^n)^2", Bound::pow(b(2), npm.clone()), p(&Bound::pow(b(2), n.clone()), 2)),
        ("2^(n+m) vs (3^n)^2", Bound::pow(b(2), npm.clone()), p(&Bound::pow(b(3), n.clone()), 2)),
        ("(3^n)^2 vs 2^(n+m)", p(&Bound::pow(b(3), n.clone()), 2), Bound::pow(b(2), npm.clone())),
        ("2^(n+m^2) vs 3^n", Bound::pow(b(2), Bound::sum([n.clone(), p(&m, 2)])), Bound::pow(b(3), n.clone())),
        ("2^(n+m) vs max(3^n,3^m)", Bound::pow(b(2), npm.clone()),
            Bound::max_of([Bound::pow(b(3), n.clone()), Bound::pow(b(3), m.clone())])),
        ("n*2^(n+m) vs n*3^n", Bound::prod([n.clone(), Bound::pow(b(2), npm.clone())]),
            Bound::prod([n.clone(), Bound::pow(b(3), n.clone())])),
        // --- finding 3: must not claim a proved negative ---
        ("2^(n*m) vs 2^max(n^2,m^2)", Bound::pow(b(2), Bound::prod([n.clone(), m.clone()])),
            Bound::pow(b(2), Bound::max_of([p(&n, 2), p(&m, 2)]))),
        // --- my own counterexample ---
        ("2^(n^2*m) vs 3^(n^2)", Bound::pow(b(2), Bound::prod([n.clone(), n.clone(), m.clone()])),
            Bound::pow(b(3), p(&n, 2))),
    ];

    for (name, left, right) in cases {
        let verdict = compare(&left, &right);
        assert!(!verdict.is_decided(), "{name} must refuse, got {verdict:?}");
        assert!(!verdict.left_covers_right(), "{name} must not pass a contract");
    }
}

#[test]
fn an_exponential_of_a_logarithm_is_a_power_and_is_compared_as_one() {
    // LAN-138. `4^(log_2 n)` is `n^2`, and `2^(log n + log m)` is `n * m`
    // once the exponent is broken up - both exactly, bar the constant factor
    // this comparator discards. Before the rewrite both sat in the
    // exponential stratum, where the stratum test alone separated them from
    // every polynomial.
    let n = Bound::var("n");
    let m = Bound::var("m");

    // `2^(log_2 n)` is `Theta(n)`: `log` is `ceil(log_b(max(1, x)))`, so the
    // value lies in `[n, 2n)`.
    assert_eq!(
        compare(&Bound::pow(b(2), Bound::log(b(2), n.clone())), &n),
        landav_compare::Comparison::Equal
    );
    // And `4^(log_2 n)` is `n^2`.
    assert_eq!(
        compare(&Bound::pow(b(4), Bound::log(b(2), n.clone())),
                &Bound::prod([n.clone(), n.clone()])),
        landav_compare::Comparison::Equal
    );
    // The review's reach case, now answered rather than refused: `n*m`
    // against `n^2` is genuinely incomparable.
    let verdict = compare(
        &Bound::pow(b(2), Bound::sum([Bound::log(b(2), n.clone()), Bound::log(b(2), m.clone())])),
        &Bound::pow(b(4), Bound::log(b(2), n.clone())),
    );
    assert!(matches!(verdict, landav_compare::Comparison::Incomparable(_)), "{verdict:?}");
    assert!(!verdict.left_covers_right());

    // A base that is not a power of the logarithm's base is a fractional
    // power, which this algebra cannot represent, so it refuses.
    let fractional = compare(&Bound::pow(b(3), Bound::log(b(2), n.clone())), &n);
    assert_eq!(
        fractional,
        landav_compare::Comparison::Unknown(landav_compare::UnknownReason::FractionalPower),
        "n^1.58 is not representable"
    );
}

#[test]
fn a_term_under_a_maximum_is_not_reported_incomparable() {
    // LAN-137. `n*m <= max(n, m)^2 = max(n^2, m^2)`, and neither arm
    // dominates `n*m` on its own. Reporting the term as uncovered made the
    // comparison `Incomparable` - a proved negative result, which the CLI
    // turns into a contract *violation* - on an ordered pair.
    let n = Bound::var("n");
    let m = Bound::var("m");
    let nm = Bound::prod([n.clone(), m.clone()]);
    let maxsq = Bound::max_of([
        Bound::prod([n.clone(), n.clone()]),
        Bound::prod([m.clone(), m.clone()]),
    ]);

    for verdict in [compare(&nm, &maxsq), compare(&maxsq, &nm)] {
        assert!(
            !matches!(verdict, landav_compare::Comparison::Incomparable(_)),
            "a containment gap must not read as a proved negative: {verdict:?}"
        );
    }
    // The declaration holds, so it must not be reported as violated. The
    // comparator cannot yet prove it does, so it refuses.
    assert!(!compare(&nm, &maxsq).is_decided());

    // The proof that is available is still used: a strictly larger power in
    // one variable settles it, whatever the other exponents are.
    let cubed = Bound::prod([n.clone(), n.clone(), n.clone()]);
    let verdict = compare(&cubed, &maxsq);
    assert!(matches!(verdict, landav_compare::Comparison::Incomparable(_)), "{verdict:?}");
}

#[test]
fn the_cases_the_review_confirmed_correct_still_decide() {
    let n = Bound::var("n");
    let p = |x: &Bound, k: usize| Bound::prod(std::iter::repeat_n(x.clone(), k));

    // The magnitude path, which the review verified sound.
    assert_eq!(compare(&Bound::pow(b(3), n.clone()), &Bound::pow(b(2), n.clone())),
        landav_compare::Comparison::Dominates);
    assert_eq!(compare(&p(&Bound::pow(b(2), n.clone()), 2), &Bound::pow(b(4), n.clone())),
        landav_compare::Comparison::Equal);
    assert_eq!(
        compare(&Bound::prod([Bound::pow(b(2), n.clone()), Bound::pow(b(3), n.clone())]),
                &Bound::pow(b(5), n.clone())),
        landav_compare::Comparison::Dominates,
        "2^n*3^n is 6^n, which beats 5^n"
    );
    // The exponent path, on the case the review confirmed correct.
    assert_eq!(compare(&Bound::pow(b(2), p(&n, 2)), &Bound::pow(b(1000), n.clone())),
        landav_compare::Comparison::Dominates, "a strictly larger exponent beats any base");
}
