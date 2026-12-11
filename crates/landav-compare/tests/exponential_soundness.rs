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
use landav_compare::{Comparison, compare};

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
        (
            "2^(n+m) vs 3^n",
            Bound::pow(b(2), npm.clone()),
            Bound::pow(b(3), n.clone()),
        ),
        (
            "2^(n+m) vs 1000^n",
            Bound::pow(b(2), npm.clone()),
            Bound::pow(b(1000), n.clone()),
        ),
        (
            "2^(n+m) vs 4^n",
            Bound::pow(b(2), npm.clone()),
            Bound::pow(b(4), n.clone()),
        ),
        (
            "2^(n+m) vs (2^n)^2",
            Bound::pow(b(2), npm.clone()),
            p(&Bound::pow(b(2), n.clone()), 2),
        ),
        (
            "2^(n+m) vs (3^n)^2",
            Bound::pow(b(2), npm.clone()),
            p(&Bound::pow(b(3), n.clone()), 2),
        ),
        (
            "(3^n)^2 vs 2^(n+m)",
            p(&Bound::pow(b(3), n.clone()), 2),
            Bound::pow(b(2), npm.clone()),
        ),
        (
            "2^(n+m^2) vs 3^n",
            Bound::pow(b(2), Bound::sum([n.clone(), p(&m, 2)])),
            Bound::pow(b(3), n.clone()),
        ),
        (
            "2^(n+m) vs max(3^n,3^m)",
            Bound::pow(b(2), npm.clone()),
            Bound::max_of([Bound::pow(b(3), n.clone()), Bound::pow(b(3), m.clone())]),
        ),
        (
            "n*2^(n+m) vs n*3^n",
            Bound::prod([n.clone(), Bound::pow(b(2), npm.clone())]),
            Bound::prod([n.clone(), Bound::pow(b(3), n.clone())]),
        ),
        // --- finding 3: must not claim a proved negative ---
        (
            "2^(n*m) vs 2^max(n^2,m^2)",
            Bound::pow(b(2), Bound::prod([n.clone(), m.clone()])),
            Bound::pow(b(2), Bound::max_of([p(&n, 2), p(&m, 2)])),
        ),
        // --- my own counterexample ---
        (
            "2^(n^2*m) vs 3^(n^2)",
            Bound::pow(b(2), Bound::prod([n.clone(), n.clone(), m.clone()])),
            Bound::pow(b(3), p(&n, 2)),
        ),
    ];

    for (name, left, right) in cases {
        let verdict = compare(&left, &right);
        assert!(!verdict.is_decided(), "{name} must refuse, got {verdict:?}");
        assert!(
            !verdict.left_covers_right(),
            "{name} must not pass a contract"
        );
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
        compare(
            &Bound::pow(b(4), Bound::log(b(2), n.clone())),
            &Bound::prod([n.clone(), n.clone()])
        ),
        landav_compare::Comparison::Equal
    );
    // The review's reach case, now answered rather than refused: `n*m`
    // against `n^2` is genuinely incomparable.
    let verdict = compare(
        &Bound::pow(
            b(2),
            Bound::sum([Bound::log(b(2), n.clone()), Bound::log(b(2), m.clone())]),
        ),
        &Bound::pow(b(4), Bound::log(b(2), n.clone())),
    );
    assert!(
        matches!(verdict, landav_compare::Comparison::Incomparable(_)),
        "{verdict:?}"
    );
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

    // The declaration holds, and since the containment test it is proved to:
    // `n*m` lies on the segment between `n^2` and `m^2`, at lambda = 1/2.
    assert_eq!(
        compare(&nm, &maxsq),
        landav_compare::Comparison::DominatedBy
    );
    assert_eq!(compare(&maxsq, &nm), landav_compare::Comparison::Dominates);

    // The proof that is available is still used: a strictly larger power in
    // one variable settles it, whatever the other exponents are.
    let cubed = Bound::prod([n.clone(), n.clone(), n.clone()]);
    let verdict = compare(&cubed, &maxsq);
    assert!(
        matches!(verdict, landav_compare::Comparison::Incomparable(_)),
        "{verdict:?}"
    );
}

#[test]
fn the_cases_the_review_confirmed_correct_still_decide() {
    let n = Bound::var("n");
    let p = |x: &Bound, k: usize| Bound::prod(std::iter::repeat_n(x.clone(), k));

    // The magnitude path, which the review verified sound.
    assert_eq!(
        compare(&Bound::pow(b(3), n.clone()), &Bound::pow(b(2), n.clone())),
        landav_compare::Comparison::Dominates
    );
    assert_eq!(
        compare(
            &p(&Bound::pow(b(2), n.clone()), 2),
            &Bound::pow(b(4), n.clone())
        ),
        landav_compare::Comparison::Equal
    );
    assert_eq!(
        compare(
            &Bound::prod([Bound::pow(b(2), n.clone()), Bound::pow(b(3), n.clone())]),
            &Bound::pow(b(5), n.clone())
        ),
        landav_compare::Comparison::Dominates,
        "2^n*3^n is 6^n, which beats 5^n"
    );
    // The exponent path, on the case the review confirmed correct.
    assert_eq!(
        compare(&Bound::pow(b(2), p(&n, 2)), &Bound::pow(b(1000), n.clone())),
        landav_compare::Comparison::Dominates,
        "a strictly larger exponent beats any base"
    );
}

#[test]
fn a_term_in_an_exponent_that_costs_nothing_does_not_annihilate_the_rest() {
    // `b^(x + y) = b^x * b^y` builds each term's monomials and multiplies
    // them together, and an exponential is never the zero class: `b^0` is 1.
    // A term contributing *no* monomials would make the product empty, and an
    // empty product is the zero class - so `2^(log(0*n) + m)`, which is
    // exactly `2^m`, was reported as costing nothing, and a declared `O(1)`
    // passed against it. `Bound::prod` deliberately does not fold `0 * n`
    // (see `bound.rs`, rule 5), so this shape really does reach the rewrite.
    let n = Bound::var("n");
    let m = Bound::var("m");
    let nothing = Bound::log(b(2), Bound::prod([Bound::constant(0), n.clone()]));
    let ghost = Bound::pow(b(2), Bound::sum([nothing, m.clone()]));

    // The bound it *is*, and the two it must not be confused with.
    assert_eq!(
        compare(&ghost, &Bound::pow(b(2), m.clone())),
        Comparison::Equal
    );
    assert!(!compare(&Bound::constant(1), &ghost).left_covers_right());
    assert!(
        !compare(&Bound::prod([n.clone(), n.clone()]), &ghost).left_covers_right(),
        "no polynomial covers 2^m"
    );
    assert!(compare(&ghost, &Bound::constant(1)).left_covers_right());
}

#[test]
fn a_constant_added_to_an_exponent_does_not_make_it_exponential() {
    // `2^(1 + log_2 n)` is in `[2n, 4n)` - `Theta(n)`. Breaking the exponent
    // up left the `1` as an `Atom::Exp` over a constant, whose stratum is
    // `Exponential`, and the stratum test alone then separated the monomial
    // from every polynomial: a declared `2^(1 + log n)` passed against a
    // derived `n^100`. A tree height is written this way, so the shape is not
    // contrived.
    let n = Bound::var("n");
    let height = Bound::pow(
        b(2),
        Bound::sum([Bound::constant(1), Bound::log(b(2), n.clone())]),
    );

    assert_eq!(compare(&height, &n), Comparison::Equal);
    assert_eq!(
        compare(&height, &Bound::prod([n.clone(), n.clone()])),
        Comparison::DominatedBy
    );
    assert!(
        !compare(&height, &Bound::prod(std::iter::repeat_n(n.clone(), 100))).left_covers_right()
    );
    // The `max` form reaches the same arm through a different route.
    let under_max = Bound::pow(
        b(2),
        Bound::max_of([Bound::constant(3), Bound::log(b(2), n.clone())]),
    );
    assert_eq!(compare(&under_max, &n), Comparison::Equal);
}

#[test]
fn an_exponent_carrying_a_logarithm_no_rewrite_reaches_refuses() {
    // `2^(3 * log_2 n)` is `Theta(n^3)`, but a constant factor makes the
    // exponent a `Prod` and only `Sum` and `Max` are broken up, so the
    // logarithm never reaches the rewrite. Taking the exponent whole as an
    // `Atom::Exp` reported it as dominating `n^5`. The rewrite that would
    // decide it is `b^(c * x) = (b^c)^x`; until then it refuses.
    let n = Bound::var("n");
    let thrice = Bound::pow(
        b(2),
        Bound::prod([Bound::constant(3), Bound::log(b(2), n.clone())]),
    );
    let fifth = Bound::prod(std::iter::repeat_n(n.clone(), 5));

    assert_eq!(
        compare(&thrice, &fifth),
        Comparison::Unknown(landav_compare::UnknownReason::UnnormalisedLogarithmInExponent)
    );
    assert!(!compare(&thrice, &fifth).left_covers_right());
    // Written as a sum, the same quantity decides - which is why the two
    // disagreeing was the tell.
    let summed = Bound::pow(
        b(2),
        Bound::sum([
            Bound::log(b(2), n.clone()),
            Bound::log(b(2), n.clone()),
            Bound::log(b(2), n.clone()),
        ]),
    );
    assert_eq!(compare(&summed, &fifth), Comparison::DominatedBy);
}

#[test]
fn a_monomial_degree_too_large_to_hold_refuses_rather_than_clamping() {
    // `Monomial::multiply` saturates, so two different growth classes that
    // both saturate would compare `Equal` - the only way this crate can call
    // two unequal classes the same. Each `2^31^(log_2 x)` level multiplies
    // every degree by 31, so thirteen levels passes `u64::MAX`.
    let big = Base::new(2_147_483_648).unwrap();
    let tower = |levels: usize| {
        let mut bound = Bound::var("n");
        for _ in 0..levels {
            bound = Bound::pow(big, Bound::log(b(2), bound));
        }
        bound
    };

    // `n^(31^4)` against `n^(31^5)`: well inside `u64`, and decided.
    assert_eq!(compare(&tower(4), &tower(5)), Comparison::DominatedBy);
    assert_eq!(compare(&tower(5), &tower(4)), Comparison::Dominates);
}

/// The overflow itself, which needs thirteen levels of nesting to reach.
///
/// This was `#[ignore]`d when the guard landed, because expansion cost
/// doubled per level of nesting and thirteen levels took minutes. `LAN-139`
/// removed the doubling - the constant-class fold no longer expands its
/// argument - and forty levels now take about a millisecond, so it runs in the
/// ordinary suite.
#[test]
fn the_degree_ceiling_fires_rather_than_reporting_two_classes_equal() {
    let big = Base::new(2_147_483_648).unwrap();
    let tower = |levels: usize| {
        let mut bound = Bound::var("n");
        for _ in 0..levels {
            bound = Bound::pow(big, Bound::log(b(2), bound));
        }
        bound
    };

    // `31^13` is 2.4e19 and `31^14` is 7.6e20, both past `u64::MAX`. Saturated
    // they are the same number, so this pair compared `Equal`.
    let verdict = compare(&tower(13), &tower(14));
    assert_eq!(
        verdict,
        Comparison::Unknown(landav_compare::UnknownReason::MonomialDegreeOverflow),
        "{verdict:?}"
    );
    assert!(!verdict.left_covers_right());
}

#[test]
fn a_logarithm_of_a_power_is_not_a_nested_logarithm() {
    // `log(log(b^y))` is `log(y)`: the inner logarithm is not one, because
    // `log(b^y) = y * log b` and `log b` is a constant.
    //
    // Leaving it as a nested `Atom::Log` was unsound rather than merely
    // imprecise. That atom's stratum is a guess - `Polylog`, whatever is
    // inside it - and `Monomial::compare` acts on the stratum *before* it
    // consults the lazy refusal, so the guess decides the comparison. The
    // bound below is exactly `n^2`, and a declared `n` was reported as
    // covering it. `LAN-141`.
    let n = Bound::var("n");
    let squared = Bound::prod([n.clone(), n.clone()]);
    let looks_nested = Bound::log(
        b(2),
        Bound::log(b(2), Bound::pow(b(2), Bound::pow(b(2), squared.clone()))),
    );

    assert_eq!(compare(&looks_nested, &squared), Comparison::Equal);
    assert_eq!(compare(&n, &looks_nested), Comparison::DominatedBy);
    assert!(!compare(&n, &looks_nested).left_covers_right());

    // A logarithm that really is nested still refuses on the comparison that
    // turns on it, which is what the lazy refusal is for.
    let truly_nested = Bound::log(b(2), Bound::log(b(2), n.clone()));
    assert_eq!(compare(&n, &truly_nested), Comparison::Dominates);
    assert!(
        !compare(&truly_nested, &Bound::log(b(2), n.clone())).is_decided(),
        "log(log n) against log n turns on the nested term, so it refuses"
    );
}

#[test]
fn a_logarithm_of_something_that_costs_nothing_costs_nothing() {
    // `log` here is `ceil(log_b(max(1, x)))`, so `log(0)` is 0 - the zero
    // class - while `log(c)` is a magnitude. Reading both as the constant
    // class made `log(0*n) * m` expand as `Theta(m)` when it is identically
    // zero, so a declared bound that costs nothing covered a derived `m`.
    // `LAN-142`.
    let n = Bound::var("n");
    let m = Bound::var("m");
    let nothing = Bound::log(b(2), Bound::prod([Bound::constant(0), n.clone()]));

    assert!(!compare(&Bound::prod([nothing.clone(), m.clone()]), &m).left_covers_right());
    assert_eq!(
        compare(&Bound::prod([nothing.clone(), m.clone()]), &m),
        Comparison::DominatedBy
    );
    // And nested, which is how it was first found.
    assert!(
        !compare(
            &Bound::log(b(2), Bound::prod([nothing.clone(), m.clone()])),
            &Bound::log(b(2), m.clone()),
        )
        .left_covers_right()
    );

    // A *power* of nothing is one, not nothing, and must not have moved.
    assert_eq!(
        compare(&Bound::pow(b(2), nothing.clone()), &Bound::constant(1)),
        Comparison::Equal
    );
    assert_eq!(
        compare(
            &Bound::pow(b(2), Bound::sum([nothing, m.clone()])),
            &Bound::pow(b(2), m)
        ),
        Comparison::Equal
    );
}

#[test]
fn a_deeply_nested_power_of_a_logarithm_expands_cheaply() {
    // `LAN-139`. The constant-class fold used to expand its argument, so a
    // `pow` of a `log` was expanded once for the fold and again for the
    // rewrite and the cost doubled per level. `MAX_DEPTH` is 512, so a
    // declaration forty levels deep is well formed and hung the CLI.
    let big = Base::new(2_147_483_648).unwrap();
    let mut bound = Bound::var("n");
    for _ in 0..40 {
        bound = Bound::pow(big, Bound::log(b(2), bound));
    }

    let started = std::time::Instant::now();
    let verdict = compare(&bound, &Bound::var("n"));
    let elapsed = started.elapsed();

    // The degree is past `u64` long before forty levels, so the answer is the
    // ceiling refusal; the point of the test is that it arrives at all.
    assert!(!verdict.is_decided(), "{verdict:?}");
    assert!(
        elapsed < std::time::Duration::from_secs(2),
        "expansion must not be exponential in depth, took {elapsed:?}"
    );
}

#[test]
fn a_verdict_a_variables_growth_contradicts_is_refused() {
    // `Monomial::compare` decides on one Hardy level at a time and returns on
    // the first that differs, so a variable appearing only at a lower level on
    // the losing side was never consulted. `n^5` against `log m` returns at
    // the polynomial level having never seen the `log m`, and `log m` cannot
    // be covered by `n^5` because `m` grows while `n` stays put. `LAN-140`.
    let n = Bound::var("n");
    let m = Bound::var("m");
    let pow = |x: &Bound, k: usize| Bound::prod(std::iter::repeat_n(x.clone(), k));
    let log = |x: &Bound| Bound::log(b(2), x.clone());

    let overlooked: Vec<(&str, Bound, Bound)> = vec![
        ("n^5 vs log m", pow(&n, 5), log(&m)),
        (
            "n^5 vs n*log m",
            pow(&n, 5),
            Bound::prod([n.clone(), log(&m)]),
        ),
        ("2^n vs m^5", Bound::pow(b(2), n.clone()), pow(&m, 5)),
        ("2^m vs n^5", Bound::pow(b(2), m.clone()), pow(&n, 5)),
        (
            // The one that rules out judging this by variable support alone:
            // the left *does* mention `m`, and still loses in it.
            "2^n*log m vs m^100",
            Bound::prod([Bound::pow(b(2), n.clone()), log(&m)]),
            pow(&m, 100),
        ),
    ];

    for (name, left, right) in overlooked {
        let verdict = compare(&left, &right);
        // A proved negative, not a refusal: each side beats the other in a
        // variable of its own, and that is a proof.
        assert!(
            matches!(verdict, Comparison::Incomparable(_)),
            "{name} must be incomparable, got {verdict:?}"
        );
        assert!(
            !verdict.left_covers_right(),
            "{name} must not pass a contract"
        );
        assert!(
            !compare(&right, &left).left_covers_right(),
            "{name}, reversed"
        );
    }
}

#[test]
fn two_exponentials_in_one_variable_are_left_to_the_bases() {
    // The hole that stopped the per-variable rates being a lexicographic
    // order. When both sides are exponential in `v` the exponentials dominate
    // whatever sits beside them, so `v^2` against `v` is not the tie-break -
    // the bases are, and a rate does not carry them.
    //
    // `eval`: at `v = 10` the left is 102_400 and the right is 10_485_760,
    // and the gap widens, so the right dominates. A lexicographic rate would
    // have claimed the opposite.
    let v = Bound::var("v");
    let left = Bound::prod([Bound::pow(b(2), v.clone()), v.clone(), v.clone()]);
    let right = Bound::prod([Bound::pow(b(4), v.clone()), v.clone()]);

    assert!(!compare(&left, &right).left_covers_right());
    assert!(
        !compare(&left, &right).is_decided(),
        "the bases differ beneath unequal cofactors"
    );
}

#[test]
fn the_veto_does_not_fire_on_a_verdict_that_was_right() {
    // The veto can only turn a decided verdict into a refusal, so the thing
    // to check is that it leaves the decided cases alone. These are the ones
    // the comparator exists to answer.
    let n = Bound::var("n");
    let m = Bound::var("m");
    let pow = |x: &Bound, k: usize| Bound::prod(std::iter::repeat_n(x.clone(), k));
    let log = |x: &Bound| Bound::log(b(2), x.clone());

    // A larger stratum, and a larger degree inside one.
    assert_eq!(
        compare(&Bound::pow(b(2), n.clone()), &pow(&n, 5)),
        Comparison::Dominates
    );
    assert_eq!(
        compare(&pow(&n, 2), &Bound::prod([n.clone(), pow(&log(&n), 5)])),
        Comparison::Dominates
    );
    // A logarithm is the whole difference.
    assert_eq!(
        compare(&Bound::prod([n.clone(), log(&n)]), &n),
        Comparison::Dominates
    );
    // An extra variable on the winning side is not a veto: it only helps.
    assert_eq!(
        compare(&Bound::prod([n.clone(), m.clone()]), &log(&n)),
        Comparison::Dominates
    );
    assert_eq!(
        compare(
            &Bound::prod([n.clone(), Bound::pow(b(2), m.clone())]),
            &Bound::pow(b(2), m.clone())
        ),
        Comparison::Dominates
    );
    // Two spellings of one quantity still tie - the exponential component of
    // a rate is a flag, so `2^n * 2^n` does not read as twice `4^n`.
    assert_eq!(
        compare(
            &pow(&Bound::pow(b(2), n.clone()), 2),
            &Bound::pow(b(4), n.clone())
        ),
        Comparison::Equal
    );
    // And a proved negative stays proved.
    assert!(matches!(
        compare(
            &Bound::prod([n.clone(), pow(&m, 2)]),
            &Bound::prod([pow(&n, 2), m.clone()])
        ),
        Comparison::Incomparable(_)
    ));
}

#[test]
fn a_nested_logarithms_depth_is_what_it_grows_like_not_how_it_is_spelled() {
    // `Rate` reads a logarithm's growth off its nesting depth, so the depth
    // has to be the real one. It used to be a count of syntactic `log` layers,
    // and expansion normalised the syntax only where the `log(b^x)` identity
    // reached: `log(log(2^n * k))` has the power inside a product, so nothing
    // cancelled and the atom was recorded two logarithms deep when it is
    // `log(n + log k)` and grows like one.
    //
    // Two rules then read that fiction. The rates found a variable each side
    // beat the other in - this comparison's strongest claim, a *proved*
    // negative - and `k * log(log(log(2^n)))`, which is exactly `k` times
    // `log(log n)`, came back incomparable to it. A readability gate stood in
    // front of both rules to stop them being computed from a depth that was
    // not there.
    //
    // `Atom::Log` now holds the depth rather than a bound to count layers of,
    // and a nested logarithm is normalised by expanding its own argument, so
    // the depth is honest by construction and the gate is gone. `LAN-143`.
    let n = Bound::var("n");
    let m = Bound::var("m");
    let k = Bound::var("k");
    let log = |x: &Bound| Bound::log(b(2), x.clone());
    let exp = |x: &Bound| Bound::pow(b(2), x.clone());

    // `log(2^n)` is `n` exactly, so the left is `k` times the right: at
    // `n = 63` both are 3 at `k = 1`, and the left is 3000 at `k = 1000`.
    // This was reported `Incomparable`, which the CLI turns into a contract
    // violation - a declaration that holds, called broken.
    let multiple = Bound::prod([k.clone(), log(&log(&log(&exp(&n))))]);
    assert_eq!(compare(&multiple, &log(&log(&n))), Comparison::Dominates);

    // `log(log(2^n * k))` is `log(n + log k)`, which is
    // `max(log n, log(log k))`. Expanding the inner logarithm first is what
    // reaches that: `log(2^n * k)` is `max(n, log k)`. Both of these were
    // refusals under the gate - sound, and the price of not guessing - and
    // the truth is decidable, so they are decided now.
    let buried = log(&log(&Bound::prod([exp(&n), k.clone()])));
    assert_eq!(compare(&buried, &log(&n)), Comparison::Dominates);
    assert_eq!(
        compare(&log(&n), &Bound::sum([buried, log(&m)])),
        Comparison::DominatedBy
    );

    // `log(log(2^(n^2)))` is `log(n^2)`, which is `2 * log n`. Logging a
    // monomial drops its exponents, because they are constant multipliers on
    // the logarithm and this comparator does not keep constants - so the
    // depth comes out 1 and not 2.
    let squared = Bound::prod([n.clone(), n.clone()]);
    assert_eq!(
        compare(&log(&log(&exp(&squared))), &log(&n)),
        Comparison::Equal
    );
}

#[test]
fn a_logarithm_of_an_exponential_is_not_covered_by_a_nested_logarithm() {
    // The false pass `LAN-143` was filed for, and the case the `LAN-140`
    // rates *endorsed* rather than caught: `rate_order` answered `Greater` and
    // confirmed the stratum test, because the depth it audits with came from
    // the same wrong reading.
    //
    // `log(2^n * m) = n + log m`, so the derived bound is `log(n + log m)`,
    // which is one logarithm deep and not two. The declared bound is
    // `m * log(log n)`. At `m = 1` the declared is `log(log n)` against a
    // derived `log n`, so the derived is unboundedly larger and the
    // declaration does not cover it. `Bound::eval` at `m = 1`: declared 2, 3,
    // 3 against derived 4, 5, 6 for `n` of 16, 32, 63.
    //
    // The stratum test decided this on its own - the declared side is
    // `Polynomial` because of the `m`, the derived side is `Polylog` - and a
    // higher stratum only dominates a lower one when the two are read in the
    // same variables. Here they are not: `m` held at 1, the declared side is
    // the *slower* of the two.
    let n = Bound::var("n");
    let m = Bound::var("m");
    let log = |x: &Bound| Bound::log(b(2), x.clone());
    let exp = |x: &Bound| Bound::pow(b(2), x.clone());

    let declared = Bound::prod([m.clone(), log(&log(&n))]);
    let derived = log(&log(&Bound::prod([exp(&n), m.clone()])));

    let verdict = compare(&declared, &derived);

    // A proved negative, not a refusal: with `m` fixed the derived side wins
    // on `n`, and with `n` fixed the declared side wins on `m`.
    assert!(
        matches!(verdict, Comparison::Incomparable(_)),
        "{verdict:?}"
    );
    assert!(
        !verdict.left_covers_right(),
        "the declaration does not cover the derived bound and must not pass"
    );
}

#[test]
fn a_logarithm_of_a_power_cancels_at_any_depth_of_the_nest() {
    // `LAN-141` cancelled `log(b^x)` one level in, which left
    // `log(log(2^n))` - which is `log n` - counted as two logarithms deep.
    // Depth is read as a growth rate, so a nest has to be cancelled all the
    // way down. `LAN-140` recursed the rewrite to do that; `LAN-143` replaced
    // it with expanding the nest's own argument, which reaches the same cases
    // and the ones a syntactic rewrite cannot see.
    let n = Bound::var("n");
    let log = |x: &Bound| Bound::log(b(2), x.clone());
    let exp = |x: &Bound| Bound::pow(b(2), x.clone());

    assert_eq!(compare(&log(&exp(&n)), &n), Comparison::Equal);
    // The cancellation's observable win: two levels down, the nest is gone
    // entirely and the atom is an ordinary `log n`, so this is decided rather
    // than refused as a nested logarithm.
    assert_eq!(compare(&log(&log(&exp(&n))), &log(&n)), Comparison::Equal);

    // Three levels down, what is left is `log(log n)` - genuinely two deep on
    // both sides. The member comparison still refuses a nested logarithm,
    // because it treats atoms as independent and `log n` and `log(log n)` are
    // not. But this is the *same* monomial on both sides, and since `LAN-137`
    // the containment test settles that without reading the atoms' growth at
    // all: each side's exponent vector is the other's, and that needs only
    // every atom to be at least one. So it is `Equal`, which it always was.
    // Normalising was never about deciding this pair: it was about the
    // *depth* not being wrong, because a wrong depth is what let the rates
    // publish a false negative.
    assert_eq!(
        compare(&log(&log(&log(&exp(&n)))), &log(&log(&n))),
        Comparison::Equal
    );
    // Where the atoms differ the dependence matters, and containment cannot
    // see it: `log n` against `log(log n)` must still never be called
    // incomparable or ordered the wrong way.
    for (left, right) in [(log(&n), log(&log(&n))), (log(&log(&n)), log(&n))] {
        let verdict = compare(&left, &right);
        assert!(
            !matches!(verdict, Comparison::Incomparable(_) | Comparison::Equal),
            "{verdict:?}"
        );
    }
    assert!(!matches!(
        compare(&log(&log(&n)), &log(&n)),
        Comparison::Dominates
    ));
}

#[test]
fn the_rates_still_answer_where_the_levels_refuse() {
    // The reconciliation must not take this away. Two sides exponential in the same
    // variable with different bases are left to the base arithmetic, which
    // refuses when the cofactors differ - but each side here is also
    // unbounded in a variable the other never mentions, and that is a proof
    // of incomparability regardless of the bases. `LAN-140`.
    let v = Bound::var("v");
    let w = Bound::var("w");
    let k = Bound::var("k");

    let verdict = compare(
        &Bound::prod([Bound::pow(b(2), v.clone()), w.clone()]),
        &Bound::prod([Bound::pow(b(4), v.clone()), k.clone()]),
    );
    assert!(
        matches!(verdict, Comparison::Incomparable(_)),
        "{verdict:?}"
    );
    assert!(!verdict.left_covers_right());
}
