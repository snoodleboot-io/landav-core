//! [`Rate`] - how fast a monomial grows in one variable.

use std::cmp::Ordering;
use std::collections::BTreeMap;

/// How fast a monomial grows in a single variable, with every other variable
/// held fixed.
///
/// # Why a comparison needs this at all
///
/// [`crate::Monomial::compare`] compares *degree maps keyed by atom*, one
/// Hardy level at a time, and returns on the first level that differs. Within
/// one variable that order is right: no number of logarithmic factors
/// overcomes a strictly larger power, so `n^2` dominates `n * log^5 n`.
///
/// Across variables it is not, because a level that never gets looked at may
/// hold the whole answer. `n^5` against `log m` differs at the polynomial
/// level and returns there, having never seen the `log m` - and `log m` cannot
/// be covered, because `m` is free to grow while `n` stays put. The same
/// mechanism made `2^n * log m` cover `m^100` and `2^m` cover `n^5`.
/// `LAN-140`.
///
/// A rate answers the question those comparisons skip: *with everything else
/// held fixed, how fast does this monomial grow in `v`?* Two monomials
/// compared variable by variable then settle the cases above, and a variable
/// in which each side beats the other is a **proof** of incomparability -
/// each wins along its own variable's path.
///
/// # The components
///
/// Ordered most significant first: exponential, then polynomial degree, then
/// logarithmic degrees. Within one variable that is the Hardy order.
///
/// The exponential component is a **flag** and not a degree, because
/// exponentials in one variable are not independent of each other: `2^n * 2^n`
/// is `4^n`, so counting two factors where another monomial has one would
/// report a strict gap between two spellings of one quantity.
///
/// # Why logarithms are indexed by depth
///
/// `log(log n)` is a logarithmic factor in `n` and so is `log n`, but no power
/// of the first reaches the second. Summing them into one degree would make
/// `(log log n)^2` outrank `log n`. So degrees are kept per nesting depth and
/// compared shallowest first, which is the order that decides: `{1: 1}` beats
/// `{2: 2}` on depth 1 alone.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Rate {
    /// Whether any exponential factor's exponent mentions this variable.
    exponential: bool,
    /// The power this variable is raised to directly.
    polynomial: u64,
    /// Nesting depth to the total degree of logarithms at that depth: `log n`
    /// is depth 1, `log(log n)` is depth 2.
    logarithmic: BTreeMap<u32, u64>,
}

impl Rate {
    /// Marks an exponential factor over this variable.
    pub const fn with_exponential(&mut self) {
        self.exponential = true;
    }

    /// Adds `times` to the power this variable is raised to.
    pub const fn with_polynomial(&mut self, times: u64) {
        self.polynomial = self.polynomial.saturating_add(times);
    }

    /// Adds `times` logarithmic factors at nesting `depth`.
    pub fn with_logarithmic(&mut self, depth: u32, times: u64) {
        let slot = self.logarithmic.entry(depth).or_insert(0);
        *slot = slot.saturating_add(times);
    }

    /// How these two rates stand, or `None` when this type cannot say.
    ///
    /// # Why this is not an [`Ord`] implementation
    ///
    /// Because it is genuinely partial, and the gap is not a technicality.
    /// When **both** sides are exponential in this variable, the exponentials
    /// dominate everything beside them, so the smaller components are not the
    /// tie-break - the bases are, and a rate does not carry them. A
    /// lexicographic order would therefore claim
    ///
    /// ```text
    /// 2^v * v^2   >   4^v * v
    /// ```
    ///
    /// on the strength of `v^2` against `v`, when at `v = 10` the left is
    /// 102 400 and the right is 10 485 760 and the gap only widens. So that
    /// case answers `None` and the exponential arithmetic in
    /// [`crate::Monomial`], which does keep the bases, decides it instead.
    ///
    /// Two rates that are exponential in this variable and agree on
    /// everything else are *not* unknown: they differ only in their
    /// exponentials, which is exactly what that arithmetic is for, so they
    /// compare [`Ordering::Equal`] here and defer.
    #[must_use]
    pub fn partial_cmp_in(&self, other: &Self) -> Option<Ordering> {
        let beneath = self
            .polynomial
            .cmp(&other.polynomial)
            .then_with(|| by_depth(&self.logarithmic, &other.logarithmic));

        match (self.exponential, other.exponential) {
            // One is exponential in this variable and the other is not, so it
            // outgrows the other whatever sits beside it.
            (true, false) => Some(Ordering::Greater),
            (false, true) => Some(Ordering::Less),
            // Neither is: the Hardy order on what is left decides.
            (false, false) => Some(beneath),
            // Both are. Equal beneath means they differ only in their
            // exponentials; anything else is the bases' business.
            (true, true) => (beneath == Ordering::Equal).then_some(Ordering::Equal),
        }
    }
}

/// Compares logarithmic degrees shallowest depth first, absent meaning zero.
///
/// Not `BTreeMap`'s own ordering, which compares the first *pair* of each and
/// so would read `{1: 1}` as less than `{2: 2}` - the opposite of the truth,
/// since `log n` dominates `(log log n)^2`.
fn by_depth(left: &BTreeMap<u32, u64>, right: &BTreeMap<u32, u64>) -> Ordering {
    let mut depths: Vec<u32> = left.keys().chain(right.keys()).copied().collect();
    depths.sort_unstable();
    depths.dedup();

    for depth in depths {
        let here = left.get(&depth).copied().unwrap_or(0);
        let there = right.get(&depth).copied().unwrap_or(0);
        match here.cmp(&there) {
            Ordering::Equal => {}
            decided => return decided,
        }
    }
    Ordering::Equal
}

#[cfg(test)]
mod tests {
    use std::cmp::Ordering;

    use super::Rate;

    fn poly(times: u64) -> Rate {
        let mut rate = Rate::default();
        rate.with_polynomial(times);
        rate
    }

    fn logs(pairs: &[(u32, u64)]) -> Rate {
        let mut rate = Rate::default();
        for (depth, times) in pairs {
            rate.with_logarithmic(*depth, *times);
        }
        rate
    }

    fn exp_with(beneath: Rate) -> Rate {
        let mut rate = beneath;
        rate.with_exponential();
        rate
    }

    #[test]
    fn the_hardy_order_holds_within_one_variable() {
        let greater = |a: &Rate, b: &Rate| a.partial_cmp_in(b) == Some(Ordering::Greater);

        assert!(greater(&exp_with(Rate::default()), &poly(1000)));
        assert!(greater(&poly(1), &logs(&[(1, 1000)])));
        assert!(greater(&poly(2), &poly(1)));
        assert!(greater(&logs(&[(1, 1)]), &Rate::default()));
    }

    #[test]
    fn a_shallower_logarithm_beats_any_power_of_a_deeper_one() {
        let greater = |a: &Rate, b: &Rate| a.partial_cmp_in(b) == Some(Ordering::Greater);

        // `log n` against `(log log n)^2`, the case that rules out summing
        // depths into one degree.
        assert!(greater(&logs(&[(1, 1)]), &logs(&[(2, 2)])));
        assert!(greater(&logs(&[(2, 1)]), &logs(&[(3, 1000)])));
        assert!(greater(&logs(&[(1, 2)]), &logs(&[(1, 1)])));
        assert_eq!(logs(&[(1, 2)]), logs(&[(1, 1), (1, 1)]));
    }

    #[test]
    fn two_exponentials_in_one_variable_are_not_ordered_by_what_sits_beside_them() {
        // `2^v * v^2` against `4^v * v`. Lexicographically the left wins on
        // `v^2` against `v`; in fact the right dominates, because the bases
        // decide and a rate does not carry them.
        assert_eq!(
            exp_with(poly(2)).partial_cmp_in(&exp_with(poly(1))),
            None,
            "the bases decide this, not the polynomial factor"
        );
        assert_eq!(
            exp_with(logs(&[(1, 3)])).partial_cmp_in(&exp_with(Rate::default())),
            None
        );
        // Equal beneath is deferred rather than refused: the two differ only
        // in their exponentials, which is what the base arithmetic is for.
        assert_eq!(
            exp_with(poly(1)).partial_cmp_in(&exp_with(poly(1))),
            Some(Ordering::Equal)
        );
        assert_eq!(
            exp_with(Rate::default()).partial_cmp_in(&exp_with(Rate::default())),
            Some(Ordering::Equal)
        );
    }

    #[test]
    fn an_exponential_outranks_a_non_exponential_whatever_sits_beside_it() {
        assert_eq!(
            exp_with(Rate::default()).partial_cmp_in(&poly(u64::MAX)),
            Some(Ordering::Greater)
        );
        assert_eq!(
            poly(u64::MAX).partial_cmp_in(&exp_with(Rate::default())),
            Some(Ordering::Less)
        );
    }
}
