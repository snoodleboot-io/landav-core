//! LAN-19 acceptance criteria, as executable checks.
//!
//! | behaviour | asserted by |
//! |---|---|
//! | stratification settles exponential against polynomial | [`an_exponential_dominates_every_polynomial`] |
//! | componentwise degrees settle polynomial against polynomial | [`a_higher_power_dominates_a_lower_one`] |
//! | mixed degrees are incomparable, with a witness | [`a_mixed_degree_pair_is_incomparable_and_says_which_terms_cross`] |
//! | logarithms decide a tie between equal powers | [`a_logarithmic_factor_breaks_a_tie_between_equal_powers`] |
//! | constants and lower-order terms are discarded | [`a_constant_factor_does_not_change_the_class`], [`a_lower_order_term_does_not_change_the_class`] |
//! | `max` and `+` are the same class | [`a_maximum_and_a_sum_of_the_same_terms_are_the_same_class`] |
//! | `omega` is the top | [`omega_dominates_every_finite_bound`] |
//! | a refusal is distinguishable from a negative result | [`an_unequal_pair_of_exponentials_refuses_rather_than_guessing`], [`a_logarithm_of_a_logarithm_refuses_rather_than_claiming_incomparability`] |
//! | a logarithm of a product splits | [`a_logarithm_of_a_product_dominates_a_logarithm_of_one_factor`], [`a_logarithm_of_a_product_equals_the_sum_of_the_logarithms`] |
//! | a logarithm of a sum is the larger logarithm | [`a_logarithm_of_a_sum_is_the_logarithm_of_the_larger_operand`] |
//! | a logarithm undoes an exponential | [`a_logarithm_of_an_exponential_is_its_exponent`] |
//! | a constant factor inside a logarithm is discarded | [`a_constant_factor_inside_a_logarithm_changes_nothing`] |
//! | the budget refuses rather than truncating | [`a_bound_too_deeply_factored_for_the_budget_refuses`] |

use landav_bound::{Base, Bound};
use landav_compare::{Comparison, ExpansionBudget, UnknownReason, compare, compare_with};

/// `n`.
fn n() -> Bound {
    Bound::var("n")
}

/// `m`.
fn m() -> Bound {
    Bound::var("m")
}

/// `base`, for a base the algebra accepts.
fn base(k: u32) -> Base {
    Base::new(k).unwrap_or(Base::new(2).unwrap_or_else(|_| unreachable!()))
}

/// `x ^ power`, as a product, which is how the engine builds one.
fn power(x: &Bound, exponent: usize) -> Bound {
    Bound::prod(std::iter::repeat_n(x.clone(), exponent))
}

#[test]
fn a_bound_is_equal_to_itself() {
    // Arrange
    let quadratic = power(&n(), 2);

    // Act
    let verdict = compare(&quadratic, &quadratic);

    // Assert
    assert_eq!(verdict, Comparison::Equal);
    assert!(verdict.left_covers_right());
}

#[test]
fn a_higher_power_dominates_a_lower_one() {
    // Arrange
    let linear = n();
    let quadratic = power(&n(), 2);

    // Act / Assert
    assert_eq!(compare(&quadratic, &linear), Comparison::Dominates);
    assert_eq!(compare(&linear, &quadratic), Comparison::DominatedBy);
    assert!(compare(&quadratic, &linear).left_covers_right());
    assert!(!compare(&linear, &quadratic).left_covers_right());
}

#[test]
fn an_exponential_dominates_every_polynomial() {
    // Arrange
    let exponential = Bound::pow(base(2), n());
    let big_polynomial = power(&n(), 100);

    // Act / Assert — stage 1 alone, with no exponent arithmetic.
    assert_eq!(
        compare(&exponential, &big_polynomial),
        Comparison::Dominates
    );
}

#[test]
fn a_mixed_degree_pair_is_incomparable_and_says_which_terms_cross() {
    // Arrange — the pair the ticket names: `n*m^2` against `n^2*m`.
    let left = Bound::prod([n(), m(), m()]);
    let right = Bound::prod([n(), n(), m()]);

    // Act
    let verdict = compare(&left, &right);

    // Assert — a proved negative result, not a refusal, and it carries the
    // evidence.
    let witness = match &verdict {
        Comparison::Incomparable(witness) => Some(witness),
        _ => None,
    };
    assert!(
        witness.is_some(),
        "expected a proved incomparability, got {verdict:?}"
    );
    if let Some(witness) = witness {
        assert_ne!(witness.left_only(), witness.right_only());
    }
    assert!(verdict.is_decided());
}

#[test]
fn a_logarithmic_factor_breaks_a_tie_between_equal_powers() {
    // Arrange
    let linear = n();
    let linearithmic = Bound::prod([n(), Bound::log(base(2), n())]);

    // Act / Assert
    assert_eq!(compare(&linearithmic, &linear), Comparison::Dominates);
    assert_eq!(compare(&linear, &linearithmic), Comparison::DominatedBy);
}

#[test]
fn a_power_dominates_any_number_of_logarithms() {
    // Arrange — polynomial degree is read before logarithmic degree, so no
    // quantity of logarithms overcomes a larger power.
    let quadratic = power(&n(), 2);
    let log = Bound::log(base(2), n());
    let linear_times_logs = Bound::prod([n(), log.clone(), log.clone(), log]);

    // Act / Assert
    assert_eq!(
        compare(&quadratic, &linear_times_logs),
        Comparison::Dominates
    );
}

#[test]
fn a_constant_factor_does_not_change_the_class() {
    // Arrange
    let quadratic = power(&n(), 2);
    let three_quadratic = Bound::prod([Bound::constant(3), n(), n()]);

    // Act / Assert — this is the case a pointwise comparator would fail, and
    // it is the most likely thing a user will write a contract against.
    assert_eq!(compare(&three_quadratic, &quadratic), Comparison::Equal);
}

#[test]
fn a_lower_order_term_does_not_change_the_class() {
    // Arrange
    let quadratic = power(&n(), 2);
    let quadratic_plus_linear = Bound::sum([power(&n(), 2), n(), Bound::constant(7)]);

    // Act / Assert
    assert_eq!(
        compare(&quadratic_plus_linear, &quadratic),
        Comparison::Equal
    );
}

#[test]
fn a_maximum_and_a_sum_of_the_same_terms_are_the_same_class() {
    // Arrange — `max(a,b) <= a+b <= 2*max(a,b)`, so the two are one class.
    let maximum = Bound::max_of([n(), power(&m(), 2)]);
    let sum = Bound::sum([n(), power(&m(), 2)]);

    // Act / Assert
    assert_eq!(compare(&maximum, &sum), Comparison::Equal);
}

#[test]
fn a_zero_bound_is_dominated_by_everything_that_grows() {
    // Arrange
    let nothing = Bound::zero();

    // Act / Assert
    assert_eq!(compare(&nothing, &n()), Comparison::DominatedBy);
    assert_eq!(compare(&nothing, &nothing), Comparison::Equal);
}

#[test]
fn every_constant_is_one_class() {
    // Act / Assert
    assert_eq!(
        compare(&Bound::constant(5), &Bound::constant(99)),
        Comparison::Equal
    );
}

#[test]
fn omega_dominates_every_finite_bound() {
    // Arrange
    let unbounded = Bound::omega();

    // Act / Assert
    assert_eq!(
        compare(&unbounded, &power(&n(), 100)),
        Comparison::Dominates
    );
    assert_eq!(
        compare(&power(&n(), 100), &unbounded),
        Comparison::DominatedBy
    );
    assert_eq!(compare(&unbounded, &unbounded), Comparison::Equal);
}

#[test]
fn a_shared_exponential_still_lets_the_polynomial_part_decide() {
    // Arrange — `2^n * n` against `2^n`.
    let exponential = Bound::pow(base(2), n());
    let heavier = Bound::prod([exponential.clone(), n()]);

    // Act / Assert
    assert_eq!(compare(&heavier, &exponential), Comparison::Dominates);
}

#[test]
fn an_unequal_pair_of_exponentials_refuses_rather_than_guessing() {
    // Arrange — `3^n` does dominate `2^n`, but neither the stratum nor a
    // componentwise test produces that, so the comparator must refuse rather
    // than call them incomparable.
    let two = Bound::pow(base(2), n());
    let three = Bound::pow(base(3), n());

    // Act
    let verdict = compare(&three, &two);

    // Assert
    assert_eq!(
        verdict,
        Comparison::Unknown(UnknownReason::ExponentsUndecided)
    );
    assert!(!verdict.is_decided());
    assert!(!verdict.left_covers_right());
}

#[test]
fn a_logarithm_of_a_product_dominates_a_logarithm_of_one_factor() {
    // Arrange — `log(n*m)` is `log n + log m`, so it dominates `log n` rather
    // than being independent of it. A componentwise test over the two as
    // distinct atoms would report incomparable, which would be a false claim;
    // expansion splits the product instead.
    let compound = Bound::log(base(2), Bound::prod([n(), m()]));
    let simple = Bound::log(base(2), n());

    // Act
    let verdict = compare(&compound, &simple);

    // Assert
    assert_eq!(verdict, Comparison::Dominates, "{verdict:?}");
    assert!(verdict.left_covers_right());
}

#[test]
fn a_logarithm_of_a_product_equals_the_sum_of_the_logarithms() {
    // The identity itself, in both directions: nothing is lost by splitting.
    let compound = Bound::log(base(2), Bound::prod([n(), m()]));
    let split = Bound::sum([Bound::log(base(2), n()), Bound::log(base(2), m())]);

    assert_eq!(compare(&compound, &split), Comparison::Equal);
    assert_eq!(compare(&split, &compound), Comparison::Equal);
}

#[test]
fn a_logarithm_of_a_sum_is_the_logarithm_of_the_larger_operand() {
    // `log(n + m)` is `log(max(n, m))` to within `log 2`, and a maximum is the
    // same class as a sum, so this lands where `log(n * m)` does. Both say
    // "whichever of the two is bigger", which is what a logarithm of either
    // shape grows like.
    let of_sum = Bound::log(base(2), Bound::sum([n(), m()]));
    let of_product = Bound::log(base(2), Bound::prod([n(), m()]));

    assert_eq!(compare(&of_sum, &of_product), Comparison::Equal);
    assert_eq!(compare(&of_sum, &Bound::log(base(2), n())), Comparison::Dominates);
}

#[test]
fn a_logarithm_of_an_exponential_is_its_exponent() {
    // `log(2^n) = n * log 2`, and the constant factor is not information this
    // comparator keeps. So the exponent is the whole answer.
    let unwound = Bound::log(base(2), Bound::pow(base(2), n()));

    assert_eq!(compare(&unwound, &n()), Comparison::Equal, "log(2^n) is n");
    // And the base of the exponential makes no difference, for the same
    // reason: `log(3^n)` is `n * log 3`.
    let other_base = Bound::log(base(2), Bound::pow(base(3), n()));
    assert_eq!(compare(&other_base, &n()), Comparison::Equal);
}

#[test]
fn a_constant_factor_inside_a_logarithm_changes_nothing() {
    // `log(3n) = log 3 + log n`. The `log 3` is a constant monomial, which any
    // other monomial dominates, so it drops out rather than being compared.
    let scaled = Bound::log(base(2), Bound::prod([Bound::constant(3), n()]));

    assert_eq!(compare(&scaled, &Bound::log(base(2), n())), Comparison::Equal);
}

#[test]
fn a_logarithm_of_a_logarithm_refuses_rather_than_claiming_incomparability() {
    // Arrange — `log(log n)` is a real class and `Atom::Log` would hold it.
    // The refusal is about placing it: it is strictly below `log n` rather
    // than independent of it, and the polylog stratum is compared
    // componentwise over atoms assumed independent. Incomparable would be a
    // false claim rather than a missing one.
    let nested = Bound::log(base(2), Bound::log(base(2), n()));
    let simple = Bound::log(base(2), n());

    // Act
    let verdict = compare(&nested, &simple);

    // Assert
    assert_eq!(
        verdict,
        Comparison::Unknown(UnknownReason::NestedLogarithm)
    );
    assert!(!verdict.is_decided());
}

#[test]
fn a_bound_too_deeply_factored_for_the_budget_refuses() {
    // Arrange — a product of sums, which distribution turns into 2^k terms.
    let factors =
        (0..8).map(|k| Bound::sum([Bound::var(format!("a{k}")), Bound::var(format!("b{k}"))]));
    let wide = Bound::prod(factors);

    // Act
    let verdict = compare_with(&wide, &n(), ExpansionBudget::new(16));

    // Assert — a refusal naming the budget, never a comparison over part of
    // the expansion.
    assert_eq!(
        verdict,
        Comparison::Unknown(UnknownReason::ExpansionBudget { budget: 16 })
    );
}

#[test]
fn an_undecidable_term_is_ignored_when_something_else_covers_it() {
    // Arrange — the right is covered by `n^2` whatever the nested logarithm on
    // the left turns out to be, so the comparator must not refuse on it.
    let nested = Bound::log(base(2), Bound::log(base(2), n()));
    let left = Bound::sum([power(&n(), 2), nested]);

    // Act
    let verdict = compare(&left, &n());

    // Assert
    assert!(
        verdict.is_decided(),
        "refused on a term it did not need: {verdict:?}"
    );
    assert!(verdict.left_covers_right());
}
