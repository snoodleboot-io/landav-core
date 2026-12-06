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
//! * the bound is **partial**, so there is nothing comparable yet;
//! * the comparison **could not be decided**.
//!
//! The last two fail closed. A contract that silently passes because the tool
//! could not do the comparison is worse than no contract at all, because the
//! user is told their bound holds. That is the single rule this module is
//! organised around, and [`ContractVerdict::honoured`] is the only thing that
//! may ever be read as a pass.

use landav_bound::Bound;
use landav_compare::{Comparison, compare};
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

/// Checks `declaration` against the bound that was derived.
///
/// `derived` is `None` when nothing was derived, and `partial` says the bound
/// that exists mentions regions this run could not account for.
#[must_use]
pub fn check(
    declaration: &CostDeclaration,
    derived: Option<&Bound>,
    partial: bool,
) -> ContractVerdict {
    let declared = match declaration {
        CostDeclaration::Unreadable { why, .. } => {
            return ContractVerdict::Unreadable {
                detail: why.to_string(),
            };
        }
        CostDeclaration::Declared { bound, .. } => bound,
    };

    let Some(derived) = derived else {
        return ContractVerdict::NotChecked {
            detail: "no bound was derived for this function".to_owned(),
        };
    };

    // A partial bound names regions that were not derived, so it is a lower
    // bound on what the function costs rather than a bound on it. Comparing a
    // declaration against it would pass contracts that the unaccounted
    // regions may well break.
    if partial {
        return ContractVerdict::NotChecked {
            detail: "the derived bound is partial, so it is not comparable yet".to_owned(),
        };
    }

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

#[cfg(test)]
mod tests {
    use super::check;
    use landav_bound::Bound;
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

    #[test]
    fn a_declaration_that_covers_the_derived_bound_is_honoured() {
        assert!(check(&declared("n^2"), Some(&linear()), false).honoured());
        assert!(check(&declared("n"), Some(&linear()), false).honoured());
    }

    #[test]
    fn a_constant_factor_does_not_break_a_contract() {
        // The most likely thing a user will ever write a contract against.
        let three_n = Bound::prod([Bound::constant(3), Bound::var("n")]);
        assert!(check(&declared("n"), Some(&three_n), false).honoured());
    }

    #[test]
    fn a_derived_bound_larger_than_the_declaration_is_a_violation() {
        let verdict = check(&declared("n"), Some(&quadratic()), false);
        assert_eq!(verdict.tag(), "violated");
        assert!(verdict.fails());
    }

    #[test]
    fn an_incomparable_pair_is_a_violation_and_says_why() {
        // `n*m^2` declared, `n^2*m` derived: neither covers the other, so the
        // declaration does not hold.
        let derived = Bound::prod([Bound::var("n"), Bound::var("n"), Bound::var("m")]);
        let verdict = check(&declared("n*m^2"), Some(&derived), false);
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
            Some(&linear()),
            false,
        );
        assert_eq!(verdict.tag(), "unreadable");
        assert!(verdict.fails());
    }

    #[test]
    fn a_partial_bound_fails_closed_rather_than_passing() {
        // The regions that were not derived are exactly the ones that might
        // break the contract.
        let verdict = check(&declared("n"), Some(&linear()), true);
        assert_eq!(verdict.tag(), "not-checked");
        assert!(verdict.fails());
        assert!(!verdict.honoured());
    }

    #[test]
    fn no_derived_bound_fails_closed() {
        let verdict = check(&declared("n"), None, false);
        assert_eq!(verdict.tag(), "not-checked");
        assert!(verdict.fails());
    }

    #[test]
    fn an_undecidable_comparison_fails_closed() {
        // `3^n` declared against `2^n` derived: the comparator refuses rather
        // than guessing, so the contract is not checked and does not pass.
        let base = |k| landav_bound::Base::new(k).unwrap_or_else(|_| unreachable!());
        let derived = Bound::pow(base(2), Bound::var("n"));
        let declaration = CostDeclaration::Declared {
            text: "3^n".to_owned(),
            bound: Bound::pow(base(3), Bound::var("n")),
        };
        let verdict = check(&declaration, Some(&derived), false);
        assert_eq!(verdict.tag(), "not-checked");
        assert!(verdict.fails());
    }
}
