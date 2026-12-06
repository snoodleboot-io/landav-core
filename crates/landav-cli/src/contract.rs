//! Checking a `@cost` declaration against what was derived (`F-014`).
//!
//! # The asymmetry this feature exists for
//!
//! Deriving a bound is hard and the coverage number says so. *Checking* one a
//! human wrote is easy, and it is the same asymmetry that made type
//! annotations succeed: inference stayed hard, checking was tractable, and
//! adoption came from people writing annotations rather than from inference
//! improving.
//!
//! # Every outcome that is not a pass
//!
//! Four of the five verdicts below are not passes, and they are kept apart
//! because they need different responses from different people:
//!
//! * the declaration is **honoured** - the declared bound covers the derived
//!   one;
//! * it is **violated** - the derived bound is larger, or the two are
//!   incomparable, which is also a failure to cover;
//! * the declaration is **unreadable** - the user's text is not a bound;
//! * the bound is **partial** and what was analysed does not settle it;
//! * the comparison **could not be decided**.
//!
//! The last two fail closed. A contract that silently passes because the tool
//! could not do the comparison is worse than no contract at all, because the
//! user is told their bound holds. That is the single rule this module is
//! organised around, and [`ContractVerdict::honoured`] is the only thing that
//! may ever be read as a pass.
//!
//! # The two verdicts need bounds of opposite kinds
//!
//! This is the rule the matching in [`check`] implements, and it is not
//! symmetric.
//!
//! **Honouring** a declaration needs an *upper* bound on the cost. Any
//! over-approximation will do: if the rounded-up bound is covered then so is
//! the truth underneath it. So [`TripCount::Exact`] and
//! [`TripCount::AtMost`] both answer a declaration in this direction.
//!
//! **Violating** one needs a cost the program *achieves*. An upper bound that
//! is merely an upper bound proves nothing here - the function may cost far
//! less than it says, and convicting on that evidence tells an author their
//! code is too slow when it is not. `AtMost` is exactly that case: it is
//! reached when a reading dominates the count (`n // 2` read as `n`) or when a
//! `break` lets the loop stop early, so the number is not claimed to be
//! reached. It therefore cannot convict, and this module's own
//! [`TripCount::Exact`] arm is the only complete bound that can.
//!
//! # A partial bound can still convict
//!
//! A hole is a variable standing for the cost of a region the engine could not
//! derive, and an unfilled one *denotes* `omega` - which is why a partial
//! bound can never establish that a declaration holds.
//!
//! It can establish that one does not. [`Bound`] is weakly monotone in every
//! variable by construction, so replacing each hole with [`Bound::zero`]
//! leaves the cost of the part that *was* derived - and the program achieves
//! at least that, because the regions left out can only add to it. If that
//! floor is already not covered by the declaration, neither is the truth. No
//! hole has to be filled to know it.
//!
//! The step that needs the program to *achieve* the floor is why this applies
//! only when `exact_elsewhere` holds. Where the analysed part was itself
//! rounded up, the floor is not a floor, and the answer is a refusal.

use landav_bound::{Bound, Substitution};
use landav_compare::{Comparison, compare};
use landav_engine::{Hole, TripCount};
use landav_python::cost_declaration::CostDeclaration;

/// What checking one declaration concluded.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ContractVerdict {
    /// The declared bound covers the derived one.
    Honoured,
    /// The derived bound is not covered by the declared one.
    Violated {
        /// Why, in a line a reader can act on.
        detail: String,
    },
    /// The declaration is not a bound.
    Unreadable {
        /// What the parser said.
        detail: String,
    },
    /// There is a declaration but nothing to compare it against yet.
    NotChecked {
        /// Why not.
        detail: String,
    },
}

impl ContractVerdict {
    /// A stable name for machine-readable output.
    ///
    /// Spelled out rather than derived, for the reason
    /// [`crate::outcome::Outcome::tag`] gives: this is a value consumers
    /// branch on, so renaming a variant must be a visible decision here
    /// rather than a silent break in someone's gate.
    #[must_use]
    pub const fn tag(&self) -> &'static str {
        match self {
            Self::Honoured => "honoured",
            Self::Violated { .. } => "violated",
            Self::Unreadable { .. } => "unreadable",
            Self::NotChecked { .. } => "not-checked",
        }
    }

    /// The line beside the tag, when there is one.
    #[must_use]
    pub fn detail(&self) -> Option<&str> {
        match self {
            Self::Honoured => None,
            Self::Violated { detail }
            | Self::Unreadable { detail }
            | Self::NotChecked { detail } => Some(detail),
        }
    }

    /// Whether this verdict may be read as a pass.
    ///
    /// Only one variant may. See the module documentation on failing closed.
    #[must_use]
    pub const fn honoured(&self) -> bool {
        matches!(self, Self::Honoured)
    }

    /// Whether this verdict should fail a build.
    ///
    /// Everything that is not a pass does, including the two that are
    /// refusals rather than negative results. A declaration nobody could
    /// check is a declaration nobody should trust.
    #[must_use]
    pub const fn fails(&self) -> bool {
        !self.honoured()
    }
}

/// Checks `declaration` against what was derived.
///
/// `derived` is `None` when the function was not analysed at all. The
/// [`TripCount`] is taken whole rather than as a bound and a flag, because the
/// partial case needs the holes themselves and not merely the knowledge that
/// there are some.
#[must_use]
pub fn check(declaration: &CostDeclaration, derived: Option<&TripCount>) -> ContractVerdict {
    let declared = match declaration {
        CostDeclaration::Unreadable { why, .. } => {
            return ContractVerdict::Unreadable {
                detail: why.to_string(),
            };
        }
        CostDeclaration::Declared { bound, .. } => bound,
    };

    match derived {
        None | Some(TripCount::Unknown) => ContractVerdict::NotChecked {
            detail: "no bound was derived for this function".to_owned(),
        },
        // The only bound that can settle the declaration either way.
        Some(TripCount::Exact(bound)) => decide(declared, bound),
        // An upper bound the program is not claimed to reach: it can honour a
        // declaration and it cannot convict one. See the module
        // documentation.
        Some(TripCount::AtMost(bound)) => match decide(declared, bound) {
            // A conviction is the one verdict this bound cannot support. Every
            // other answer `decide` gives is carried through with its own
            // detail, so a comparator refusal is not relabelled as this one.
            ContractVerdict::Violated { .. } => ContractVerdict::NotChecked {
                detail: format!(
                    "the derived bound {bound} is an upper bound the program is not \
                     known to reach, so it cannot establish that the declared \
                     {declared} is exceeded"
                ),
            },
            settled => settled,
        },
        Some(TripCount::Partial {
            bound,
            holes,
            exact_elsewhere: true,
        }) => decide_partial(declared, bound, holes),
        // Partial *and* rounded up outside the holes, so neither direction is
        // available: there is no upper bound on the whole function and no
        // floor the program is known to reach.
        Some(TripCount::Partial { holes, .. }) => ContractVerdict::NotChecked {
            detail: format!(
                "the derived bound is partial and the part outside the {} that {} not \
                 derived was itself rounded up",
                regions(holes.len()),
                verb(holes.len()),
            ),
        },
    }
}

/// Checks a declaration against a bound with no unanalysed region in it.
fn decide(declared: &Bound, derived: &Bound) -> ContractVerdict {
    match compare(declared, derived) {
        Comparison::Equal | Comparison::Dominates => ContractVerdict::Honoured,
        Comparison::DominatedBy => ContractVerdict::Violated {
            detail: format!("the derived bound {derived} exceeds the declared {declared}"),
        },
        // Incomparable is a failure to cover, not a pass: there is a valuation
        // at which the derived bound exceeds the declared one, which is
        // exactly what a contract forbids. It is reported differently because
        // the fix is different - the declaration is the wrong *shape*, not
        // merely too small.
        Comparison::Incomparable(_) => ContractVerdict::Violated {
            detail: format!(
                "the derived bound {derived} is not covered by the declared {declared}; \
                 neither dominates the other, so each exceeds the other somewhere"
            ),
        },
        Comparison::Unknown(why) => ContractVerdict::NotChecked {
            detail: format!("the comparison could not be decided: {why}"),
        },
    }
}

/// Checks a declaration against a bound that still mentions unanalysed
/// regions.
///
/// Zeroing the holes gives the cost of the part that *was* analysed, which is
/// a lower bound on the truth - see the module documentation. So this function
/// may return [`ContractVerdict::Violated`] and may never return
/// [`ContractVerdict::Honoured`]: covering the floor says nothing whatever
/// about the regions above it.
fn decide_partial(declared: &Bound, bound: &Bound, holes: &[Hole]) -> ContractVerdict {
    let floor = Substitution::from_bindings(
        holes.iter().map(|hole| (hole.var(), Bound::zero())),
    );

    // `apply_checked` and not `apply`. `apply` widens to `omega` when a budget
    // is exceeded, which is sound for an upper bound and exactly wrong here:
    // an `omega` floor is not covered by any declaration, so the run would
    // report a violation on the strength of a budget rather than of the
    // program. Refusing is the only honest answer.
    let Ok(analysed) = floor.apply_checked(bound) else {
        return ContractVerdict::NotChecked {
            detail: format!(
                "the derived bound is partial and the {} that {} not derived \
                 could not be separated from the part that was",
                regions(holes.len()),
                verb(holes.len()),
            ),
        };
    };

    match compare(declared, &analysed) {
        Comparison::DominatedBy | Comparison::Incomparable(_) => ContractVerdict::Violated {
            detail: format!(
                "the analysed part alone, {analysed}, is not covered by the declared \
                 {declared}, and the {} that {} not derived can only add to it",
                regions(holes.len()),
                verb(holes.len()),
            ),
        },
        Comparison::Equal | Comparison::Dominates | Comparison::Unknown(_) => {
            ContractVerdict::NotChecked {
                detail: format!(
                    "the declared {declared} covers the analysed part {analysed}, but the {} \
                     that {} not derived may exceed it",
                    regions(holes.len()),
                    verb(holes.len()),
                ),
            }
        }
    }
}

/// `1 region` or `3 regions`, for a message a person reads.
fn regions(count: usize) -> String {
    if count == 1 {
        "1 region".to_owned()
    } else {
        format!("{count} regions")
    }
}

/// The verb that agrees with [`regions`].
const fn verb(count: usize) -> &'static str {
    if count == 1 { "was" } else { "were" }
}

#[cfg(test)]
mod tests {
    use super::check;
    use landav_bound::Bound;
    use landav_engine::{Hole, TripCount};
    use landav_python::cost_declaration::CostDeclaration;
    use landav_python::cost_expression::parse;

    /// A readable declaration of `text`.
    fn declared(text: &str) -> CostDeclaration {
        CostDeclaration::Declared {
            text: text.to_owned(),
            bound: parse(text).unwrap_or_else(|_| Bound::omega()),
        }
    }

    /// `n`, and `n^2` as the engine would build it.
    fn linear() -> Bound {
        Bound::var("n")
    }
    fn quadratic() -> Bound {
        Bound::prod([Bound::var("n"), Bound::var("n")])
    }

    /// A complete, exactly derived bound of `bound`.
    fn exact(bound: Bound) -> TripCount {
        TripCount::Exact(bound)
    }

    /// A bound of `bound` with one unanalysed region in it.
    ///
    /// The hole's variable is whatever [`Hole`] names it, so a test builds the
    /// bound *from* the hole rather than writing the name out.
    fn partial(build: impl FnOnce(&Bound) -> Bound) -> TripCount {
        let hole = Hole::new(0, "while", landav_bound::Origin::new("m.py:7:5"));
        TripCount::Partial {
            bound: build(&hole.as_bound()),
            holes: vec![hole],
            exact_elsewhere: true,
        }
    }

    #[test]
    fn a_declaration_that_covers_the_derived_bound_is_honoured() {
        assert!(check(&declared("n^2"), Some(&exact(linear()))).honoured());
        assert!(check(&declared("n"), Some(&exact(linear()))).honoured());
    }

    #[test]
    fn a_rounded_up_bound_can_still_honour_a_declaration() {
        // A `@cost` declaration is an upper-bound claim, so covering an
        // over-approximation covers the truth underneath it.
        assert!(check(&declared("n"), Some(&TripCount::AtMost(linear()))).honoured());
    }

    #[test]
    fn a_rounded_up_bound_cannot_convict() {
        // `AtMost` is an upper bound the program is not claimed to reach - a
        // `break` may stop the loop on the first iteration. Convicting on it
        // would tell an author their code is too slow when it may not be.
        let verdict = check(&declared("n"), Some(&TripCount::AtMost(quadratic())));
        assert_eq!(verdict.tag(), "not-checked", "{verdict:?}");
        assert!(verdict.fails());
    }

    #[test]
    fn a_partial_bound_rounded_up_outside_its_holes_cannot_convict() {
        // The floor is only a floor when the analysed part is exact. Here it
        // is not, so there is nothing the program is known to reach.
        let hole = Hole::new(0, "while", landav_bound::Origin::new("m.py:7:5"));
        let verdict = check(
            &declared("n"),
            Some(&TripCount::Partial {
                bound: Bound::sum([quadratic(), hole.as_bound()]),
                holes: vec![hole],
                exact_elsewhere: false,
            }),
        );
        assert_eq!(verdict.tag(), "not-checked", "{verdict:?}");
        assert!(verdict.fails());
    }

    #[test]
    fn a_constant_factor_does_not_break_a_contract() {
        // The most likely thing a user will ever write a contract against.
        let three_n = Bound::prod([Bound::constant(3), Bound::var("n")]);
        assert!(check(&declared("n"), Some(&exact(three_n))).honoured());
    }

    #[test]
    fn a_derived_bound_larger_than_the_declaration_is_a_violation() {
        let verdict = check(&declared("n"), Some(&exact(quadratic())));
        assert_eq!(verdict.tag(), "violated");
        assert!(verdict.fails());
    }

    #[test]
    fn an_incomparable_pair_is_a_violation_and_says_why() {
        // `n*m^2` declared, `n^2*m` derived: neither covers the other, so the
        // declaration does not hold.
        let derived = Bound::prod([Bound::var("n"), Bound::var("n"), Bound::var("m")]);
        let verdict = check(&declared("n*m^2"), Some(&exact(derived)));
        assert_eq!(verdict.tag(), "violated");
        assert!(
            verdict
                .detail()
                .is_some_and(|detail| detail.contains("neither dominates")),
            "the detail should say the shapes cross: {verdict:?}"
        );
    }

    #[test]
    fn an_unreadable_declaration_never_passes() {
        let verdict = check(
            &CostDeclaration::Unreadable {
                text: "n^".to_owned(),
                why: landav_python::cost_expression_error::CostExpressionError::Empty,
            },
            Some(&exact(linear())),
        );
        assert_eq!(verdict.tag(), "unreadable");
        assert!(verdict.fails());
    }

    #[test]
    fn a_partial_bound_that_fits_so_far_is_still_not_a_pass() {
        // `n + #hole0` against a declared `n`: the analysed part fits, and the
        // hole may yet be anything at all. Covering the floor is not a pass.
        let verdict = check(
            &declared("n"),
            Some(&partial(|hole| Bound::sum([Bound::var("n"), hole.clone()]))),
        );
        assert_eq!(verdict.tag(), "not-checked");
        assert!(verdict.fails());
        assert!(!verdict.honoured());
    }

    #[test]
    fn a_partial_bound_whose_analysed_part_already_exceeds_the_declaration_is_violated() {
        // `n^2 + #hole0` against a declared `n`. The hole is unanalysed, but
        // the `n^2` beside it was derived and already breaks the contract -
        // and no value of the hole can bring it back under, because the
        // algebra has no subtraction. This is the case that used to report
        // `not-checked` and lose a real finding.
        let verdict = check(
            &declared("n"),
            Some(&partial(|hole| Bound::sum([quadratic(), hole.clone()]))),
        );
        assert_eq!(verdict.tag(), "violated");
        assert!(verdict.fails());
    }

    #[test]
    fn a_partial_bound_whose_shape_crosses_the_declaration_is_violated() {
        // The analysed part and the declaration are incomparable, which is a
        // failure to cover for the same reason it is on a complete bound.
        let crossing = Bound::prod([Bound::var("n"), Bound::var("n"), Bound::var("m")]);
        let verdict = check(
            &declared("n*m^2"),
            Some(&partial(|hole| Bound::sum([crossing.clone(), hole.clone()]))),
        );
        assert_eq!(verdict.tag(), "violated");
    }

    #[test]
    fn a_hole_in_a_product_leaves_nothing_to_judge() {
        // Zeroing a hole that multiplies collapses the whole product, so the
        // floor is `0` and proves nothing. Sound and useless, which is the
        // honest trade: the alternative is a floor that is not a floor.
        let verdict = check(
            &declared("n"),
            Some(&partial(|hole| Bound::prod([quadratic(), hole.clone()]))),
        );
        assert_eq!(verdict.tag(), "not-checked");
    }

    #[test]
    fn a_wholly_unanalysed_function_fails_closed() {
        // The hole *is* the bound, so the floor is `0` and settles nothing.
        let verdict = check(&declared("n"), Some(&partial(|hole| hole.clone())));
        assert_eq!(verdict.tag(), "not-checked");
        assert!(verdict.fails());
    }

    #[test]
    fn no_derived_bound_fails_closed() {
        for derived in [None, Some(&TripCount::Unknown)] {
            let verdict = check(&declared("n"), derived);
            assert_eq!(verdict.tag(), "not-checked");
            assert!(verdict.fails());
        }
    }

    #[test]
    fn a_larger_base_than_the_code_needs_is_a_loose_declaration_and_holds() {
        // `3^n` declared against `2^n` derived. The declaration is loose and a
        // loose declaration holds - `LAN-19`'s exponential comparison is what
        // makes this reachable; before it the pair refused and the contract
        // failed closed on a bound that was perfectly true.
        let base = |k| landav_bound::Base::new(k).unwrap_or_else(|_| unreachable!());
        let derived = Bound::pow(base(2), Bound::var("n"));
        let declaration = CostDeclaration::Declared {
            text: "3^n".to_owned(),
            bound: Bound::pow(base(3), Bound::var("n")),
        };
        assert!(check(&declaration, Some(&exact(derived))).honoured());
    }

    #[test]
    fn a_smaller_base_than_the_code_needs_is_a_violation() {
        // The other direction: `2^n` declared on a function that costs `3^n`.
        let base = |k| landav_bound::Base::new(k).unwrap_or_else(|_| unreachable!());
        let derived = Bound::pow(base(3), Bound::var("n"));
        let declaration = CostDeclaration::Declared {
            text: "2^n".to_owned(),
            bound: Bound::pow(base(2), Bound::var("n")),
        };
        let verdict = check(&declaration, Some(&exact(derived)));
        assert_eq!(verdict.tag(), "violated");
    }

    #[test]
    fn an_undecidable_comparison_fails_closed() {
        // `4^n` declared, written as `2^(2n)`, against `2^n` derived. The
        // declaration is *true* - `4^n` does cover `2^n` - and the comparator
        // still cannot say so, because `2n` and `n` are the same growth class
        // and a constant factor inside an exponent is the one place this
        // comparator's own discarding of constants does not hold.
        //
        // So the contract fails on a bound that holds. That is the fail-closed
        // rule working as intended: the alternative is passing declarations
        // nobody checked.
        let base = |k| landav_bound::Base::new(k).unwrap_or_else(|_| unreachable!());
        let derived = Bound::pow(base(2), Bound::var("n"));
        let declaration = CostDeclaration::Declared {
            text: "2^(2n)".to_owned(),
            bound: Bound::pow(
                base(2),
                Bound::prod([Bound::constant(2), Bound::var("n")]),
            ),
        };
        let verdict = check(&declaration, Some(&exact(derived)));
        assert_eq!(verdict.tag(), "not-checked", "{verdict:?}");
        assert!(verdict.fails());
    }
}
