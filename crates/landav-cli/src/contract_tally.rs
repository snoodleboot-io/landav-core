//! [`ContractTally`] - what became of the `@cost` declarations a run saw.

use crate::contract::ContractVerdict;

/// The run's `@cost` declarations, counted by verdict. `LAN-9`.
///
/// # Why the summary needs this and not a single failure count
///
/// The rest of the summary line counts *units* - findings, waivers, files
/// nothing could be concluded about - and a declaration is a unit, so it
/// belongs on that line. Without it a failed contract produces `0 finding(s),
/// ..., 0 inconclusive` beside exit `1`, which reads as a defect in the tool;
/// [`crate::resource::selected`] carries the same argument for the resource
/// clause and reached the same conclusion.
///
/// The failure kinds are kept apart because they are different jobs. A
/// **violated** declaration is a disagreement between the code and its author:
/// one of the two is wrong and a person has to decide which. A **not-checked**
/// one is this tool's shortfall, and nothing in the author's code will fix it.
/// Summing them would tell a reader their contracts are failing without saying
/// whether that is their problem.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ContractTally {
    honoured: usize,
    violated: usize,
    unreadable: usize,
    not_checked: usize,
}

impl ContractTally {
    /// Counts one verdict.
    pub const fn record(&mut self, verdict: &ContractVerdict) {
        let counter = match verdict {
            ContractVerdict::Honoured => &mut self.honoured,
            ContractVerdict::Violated { .. } => &mut self.violated,
            ContractVerdict::Unreadable { .. } => &mut self.unreadable,
            ContractVerdict::NotChecked { .. } => &mut self.not_checked,
        };
        *counter += 1;
    }

    /// How many declarations the run saw.
    #[must_use]
    pub const fn declared(&self) -> usize {
        self.honoured + self.violated + self.unreadable + self.not_checked
    }

    /// How many did not pass.
    ///
    /// Everything that is not [`ContractVerdict::Honoured`], for the reason
    /// [`ContractVerdict::fails`] gives.
    #[must_use]
    pub const fn failed(&self) -> usize {
        self.declared() - self.honoured
    }

    /// How many held.
    #[must_use]
    pub const fn honoured(&self) -> usize {
        self.honoured
    }

    /// How many the derived bound exceeds, or whose shape it crosses.
    #[must_use]
    pub const fn violated(&self) -> usize {
        self.violated
    }

    /// How many are not a readable bound.
    #[must_use]
    pub const fn unreadable(&self) -> usize {
        self.unreadable
    }

    /// How many this run could not settle either way.
    #[must_use]
    pub const fn not_checked(&self) -> usize {
        self.not_checked
    }

    /// The summary clause, or `None` when the run saw no declaration.
    ///
    /// Silent on a run with none, rather than printing `0 of 0`. The greppable
    /// -on-every-run argument that puts the waiver counts on the line
    /// unconditionally does not reach here: those numbers can climb without
    /// anyone touching the project's source, whereas a first declaration is a
    /// visible act by an author. A project that has not adopted contracts
    /// reads the summary it always read, which is the same trade
    /// [`crate::check`]'s skipped clause makes.
    ///
    /// Once there *is* a declaration the clause is printed whether or not any
    /// failed, so a CI job watching the number has it on every run from then
    /// on.
    #[must_use]
    pub fn clause(&self) -> Option<String> {
        if self.declared() == 0 {
            return None;
        }

        let mut clause = format!(
            "contracts: {} of {} honoured",
            self.honoured,
            self.declared()
        );

        // Only the kinds that happened, so the common failure reads as one
        // thing rather than as a row of zeroes to be scanned past.
        let kinds = [
            (self.violated, "violated"),
            (self.unreadable, "unreadable"),
            (self.not_checked, "not checked"),
        ];
        let broken: Vec<String> = kinds
            .iter()
            .filter(|(count, _)| *count > 0)
            .map(|(count, name)| format!("{count} {name}"))
            .collect();
        if !broken.is_empty() {
            clause.push_str(&format!(" ({})", broken.join(", ")));
        }
        Some(clause)
    }
}

#[cfg(test)]
mod tests {
    use super::ContractTally;
    use crate::contract::ContractVerdict;

    /// A verdict of each kind, for a test that needs one.
    fn violated() -> ContractVerdict {
        ContractVerdict::Violated {
            detail: "too slow".to_owned(),
        }
    }
    fn not_checked() -> ContractVerdict {
        ContractVerdict::NotChecked {
            detail: "no bound".to_owned(),
        }
    }
    fn unreadable() -> ContractVerdict {
        ContractVerdict::Unreadable {
            detail: "not a bound".to_owned(),
        }
    }

    #[test]
    fn a_run_with_no_declaration_adds_no_clause() {
        // A project that has not adopted contracts reads the summary it always
        // read.
        assert_eq!(ContractTally::default().clause(), None);
        assert_eq!(ContractTally::default().declared(), 0);
        assert_eq!(ContractTally::default().failed(), 0);
    }

    #[test]
    fn declarations_that_all_hold_are_still_counted() {
        // On the line from the first declaration onward, so a CI job watching
        // the number sees it go down the day it does.
        let mut tally = ContractTally::default();
        tally.record(&ContractVerdict::Honoured);
        tally.record(&ContractVerdict::Honoured);
        assert_eq!(
            tally.clause(),
            Some("contracts: 2 of 2 honoured".to_owned())
        );
        assert_eq!(tally.failed(), 0);
    }

    #[test]
    fn the_failure_kinds_are_named_separately() {
        // A violation is the author's decision to make; a refusal is this
        // tool's shortfall. Summing them would hide which.
        let mut tally = ContractTally::default();
        tally.record(&ContractVerdict::Honoured);
        tally.record(&violated());
        tally.record(&not_checked());
        let clause = tally.clause().unwrap_or_default();
        assert_eq!(
            clause,
            "contracts: 1 of 3 honoured (1 violated, 1 not checked)"
        );
        assert_eq!(tally.failed(), 2);
    }

    #[test]
    fn a_kind_that_did_not_happen_is_not_listed() {
        // Otherwise the common case is a row of zeroes to scan past.
        let mut tally = ContractTally::default();
        tally.record(&violated());
        let clause = tally.clause().unwrap_or_default();
        assert!(!clause.contains("unreadable"), "{clause}");
        assert!(!clause.contains("not checked"), "{clause}");
    }

    #[test]
    fn every_verdict_that_is_not_honoured_counts_as_a_failure() {
        // The tally's `failed` and the verdict's own `fails` are one rule, and
        // a new variant must not be able to pass silently through this.
        for verdict in [violated(), unreadable(), not_checked()] {
            let mut tally = ContractTally::default();
            tally.record(&verdict);
            assert_eq!(tally.failed(), 1, "{verdict:?}");
            assert_eq!(tally.failed(), usize::from(verdict.fails()));
        }
        let mut tally = ContractTally::default();
        tally.record(&ContractVerdict::Honoured);
        assert_eq!(tally.failed(), 0);
    }

    #[test]
    fn the_counts_sum_to_what_was_declared() {
        let mut tally = ContractTally::default();
        tally.record(&ContractVerdict::Honoured);
        tally.record(&violated());
        tally.record(&unreadable());
        tally.record(&not_checked());
        assert_eq!(tally.declared(), 4);
        assert_eq!(tally.failed(), 3);
        assert_eq!(
            tally.clause(),
            Some("contracts: 1 of 4 honoured (1 violated, 1 unreadable, 1 not checked)".to_owned())
        );
    }
}
