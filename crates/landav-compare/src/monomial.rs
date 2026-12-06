//! [`Monomial`] - a product of atoms, compared asymptotically.

use std::collections::BTreeMap;

use crate::atom::Atom;
use crate::hardy_level::HardyLevel;
use crate::monomial_order::MonomialOrder;
use crate::unknown_reason::UnknownReason;

/// A product of [`Atom`]s with multiplicities, and no coefficient.
///
/// # Why there is no coefficient
///
/// This comparator decides growth, so a constant factor is not information it
/// may keep: `3 * n^2` and `n^2` are the same class, and a comparator that
/// distinguished them would fail a `@cost("n^2")` contract on a bound of
/// `3n^2`, which is the single most likely thing a user will write. Constants
/// are folded away during expansion. A monomial with no atoms at all is the
/// constant class, and one coefficient is as good as another.
///
/// `omega` is not a coefficient either. It is the top of the lattice rather
/// than a magnitude, so a bound carrying it is handled whole, before anything
/// is expanded.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Monomial {
    /// Atom to its exponent. An absent atom has exponent zero; an atom is
    /// never stored with exponent zero, so equal maps mean equal monomials.
    factors: BTreeMap<Atom, u64>,
}

impl Monomial {
    /// The constant monomial - the empty product.
    #[must_use]
    pub fn constant() -> Self {
        Self {
            factors: BTreeMap::new(),
        }
    }

    /// Multiplies in `atom`, `times` more of it.
    pub fn multiply(&mut self, atom: Atom, times: u64) {
        if times == 0 {
            return;
        }
        let slot = self.factors.entry(atom).or_insert(0);
        *slot = slot.saturating_add(times);
    }

    /// Multiplies in every factor of `other`.
    pub fn absorb(&mut self, other: &Self) {
        for (atom, times) in &other.factors {
            self.multiply(atom.clone(), *times);
        }
    }

    /// The atoms and their exponents.
    #[must_use]
    pub const fn factors(&self) -> &BTreeMap<Atom, u64> {
        &self.factors
    }

    /// Which stratum this monomial sits in: the highest of its atoms'.
    #[must_use]
    pub fn level(&self) -> HardyLevel {
        self.factors
            .keys()
            .map(Atom::level)
            .max()
            .unwrap_or(HardyLevel::Constant)
    }

    /// Compares two monomials asymptotically.
    ///
    /// # The order of the three tests, and why it is that order
    ///
    /// 1. **Stratum.** A higher [`HardyLevel`] dominates a lower one outright,
    ///    whatever the exponents. This settles `2^n` against `n^1000` without
    ///    arithmetic.
    /// 2. **Variable degrees, componentwise.** Within a stratum the polynomial
    ///    part decides, and it decides *first*: no number of logarithmic
    ///    factors overcomes a strictly larger power, so `n^2` dominates
    ///    `n * log^5 n`. Mixed degrees - some larger, some smaller - are
    ///    incomparable, and that is the `n*m^2` against `n^2*m` case the
    ///    ticket names.
    /// 3. **Logarithmic degrees, componentwise.** Only consulted when every
    ///    variable degree is equal, where they are the whole difference:
    ///    `n log n` against `n`.
    ///
    /// # Where it refuses
    ///
    /// An exponential is decided only when both sides carry **the same**
    /// exponential factors. `2^n * n` against `2^n` is then the polynomial
    /// question that is left, and useful. `2^n` against `3^n` is not: the
    /// bases differ, the right answer is that `3^n` dominates, and neither a
    /// componentwise test nor a stratum test produces it - a componentwise
    /// test would call them incomparable, which is a false claim rather than a
    /// missing one. So unequal exponentials refuse, and the general case is a
    /// follow-up rather than a guess.
    ///
    /// Steps 2 and 3 treat distinct atoms as **independent**, which is what
    /// makes a componentwise comparison sound. That holds for distinct
    /// variables and for logarithms of distinct variables. It does *not* hold
    /// for a logarithm of a compound argument: `log(n*m)` is `log n + log m`,
    /// so it dominates `log n` rather than being independent of it, and a
    /// componentwise test would call them incomparable - a false claim rather
    /// than a missing one.
    ///
    /// Rather than refuse those, [`crate::expansion`] rewrites them, so every
    /// logarithm reaching this function has a bare variable inside it. The
    /// check in [`Self::refusal`] is what holds that invariant for a monomial
    /// assembled by hand rather than expanded.
    #[must_use]
    pub fn compare(&self, other: &Self) -> MonomialOrder {
        match self.level().cmp(&other.level()) {
            std::cmp::Ordering::Greater => return MonomialOrder::Dominates,
            std::cmp::Ordering::Less => return MonomialOrder::DominatedBy,
            std::cmp::Ordering::Equal => {}
        }

        if let Some(refusal) = self.refusal().or_else(|| other.refusal()) {
            return MonomialOrder::Undecided(refusal);
        }

        if self.degrees(HardyLevel::Exponential) != other.degrees(HardyLevel::Exponential) {
            return MonomialOrder::Undecided(UnknownReason::ExponentsUndecided);
        }

        match componentwise(
            &self.degrees(HardyLevel::Polynomial),
            &other.degrees(HardyLevel::Polynomial),
        ) {
            Componentwise::Greater => MonomialOrder::Dominates,
            Componentwise::Less => MonomialOrder::DominatedBy,
            Componentwise::Mixed => MonomialOrder::Incomparable,
            Componentwise::Same => match componentwise(
                &self.degrees(HardyLevel::Polylog),
                &other.degrees(HardyLevel::Polylog),
            ) {
                Componentwise::Greater => MonomialOrder::Dominates,
                Componentwise::Less => MonomialOrder::DominatedBy,
                Componentwise::Mixed => MonomialOrder::Incomparable,
                Componentwise::Same => MonomialOrder::Equal,
            },
        }
    }

    /// The atoms of one stratum, with their exponents.
    fn degrees(&self, level: HardyLevel) -> BTreeMap<&Atom, u64> {
        self.factors
            .iter()
            .filter(|(atom, _)| atom.level() == level)
            .map(|(atom, times)| (atom, *times))
            .collect()
    }

    /// Why this monomial cannot take part in a componentwise comparison, if it
    /// cannot. See [`Monomial::compare`] for the reasoning.
    fn refusal(&self) -> Option<UnknownReason> {
        use landav_bound::{BoundKind, TransKind};

        self.factors.keys().find_map(|atom| match atom {
            Atom::Log { arg } => match arg.bound().kind() {
                // The invariant `crate::expansion` establishes.
                BoundKind::Var(_) => None,
                // The one shape expansion leaves compound, so that a term the
                // comparison does not need cannot sink the whole answer.
                BoundKind::Trans {
                    kind: TransKind::Log,
                    ..
                } => Some(UnknownReason::NestedLogarithm),
                // Not reachable from `crate::compare`, which normalises every
                // other argument shape away. Reachable here because `Monomial`
                // is public and `multiply` takes any atom, and a wrong answer
                // from a hand-built monomial would be worse than a refusal.
                _ => Some(UnknownReason::LogArgumentUndecided),
            },
            _ => None,
        })
    }
}

/// The result of comparing two exponent vectors componentwise.
enum Componentwise {
    /// Every exponent equal.
    Same,
    /// Every exponent at least as large, and one strictly larger.
    Greater,
    /// Every exponent no larger, and one strictly smaller.
    Less,
    /// Some larger and some smaller: genuinely incomparable.
    Mixed,
}

/// Compares two exponent vectors over the union of their atoms, an absent atom
/// counting as exponent zero.
fn componentwise(left: &BTreeMap<&Atom, u64>, right: &BTreeMap<&Atom, u64>) -> Componentwise {
    let mut any_greater = false;
    let mut any_less = false;

    for atom in left.keys().chain(right.keys()) {
        let here = left.get(atom).copied().unwrap_or(0);
        let there = right.get(atom).copied().unwrap_or(0);
        if here > there {
            any_greater = true;
        }
        if here < there {
            any_less = true;
        }
    }

    match (any_greater, any_less) {
        (false, false) => Componentwise::Same,
        (true, false) => Componentwise::Greater,
        (false, true) => Componentwise::Less,
        (true, true) => Componentwise::Mixed,
    }
}
