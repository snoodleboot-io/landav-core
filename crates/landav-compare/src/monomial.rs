//! [`Monomial`] - a product of atoms, compared asymptotically.

use std::collections::BTreeMap;

use crate::atom::Atom;
use crate::canonical_key::CanonicalKey;
use crate::expansion_budget::ExpansionBudget;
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
    /// # Unequal exponentials
    ///
    /// Exponentials are *not* compared componentwise, because they are not
    /// independent of each other in the way distinct variables are: `4^n` is
    /// `2^n * 2^n`, so a componentwise test over `Exp` atoms would call them
    /// incomparable. [`compare_exponentials`] decides them arithmetically
    /// instead, and only once the factors beside them agree - see
    /// [`UnknownReason::ExponentialCofactorDiffers`] for why that condition is
    /// there.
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
    pub fn compare(&self, other: &Self, budget: ExpansionBudget) -> MonomialOrder {
        match self.level().cmp(&other.level()) {
            std::cmp::Ordering::Greater => return MonomialOrder::Dominates,
            std::cmp::Ordering::Less => return MonomialOrder::DominatedBy,
            std::cmp::Ordering::Equal => {}
        }

        if let Some(refusal) = self.refusal().or_else(|| other.refusal()) {
            return MonomialOrder::Undecided(refusal);
        }

        let mine = self.degrees(HardyLevel::Exponential);
        let theirs = other.degrees(HardyLevel::Exponential);
        if mine != theirs {
            // An unequal exponential pair settles the whole comparison when
            // nothing else differs, because no polynomial or logarithmic
            // factor can close an exponential gap. When something else does
            // differ the gap may be closed - by a factor in a variable the
            // exponent never mentions - so this refuses instead.
            if self.degrees(HardyLevel::Polynomial) != other.degrees(HardyLevel::Polynomial)
                || self.degrees(HardyLevel::Polylog) != other.degrees(HardyLevel::Polylog)
            {
                return MonomialOrder::Undecided(
                    UnknownReason::ExponentialCofactorDiffers,
                );
            }
            return compare_exponentials(&mine, &theirs, budget);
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

    /// Whether this monomial provably exceeds the *maximum* of `those`.
    ///
    /// # Why a proof is needed at all
    ///
    /// A side's growth is the maximum of its monomials, and a monomial can lie
    /// under that maximum without lying under any single member of it:
    /// `n*m <= max(n, m)^2 = max(n^2, m^2)`, while neither `n^2` nor `m^2`
    /// dominates `n*m` on its own - each is componentwise mixed against it.
    /// So "no member covers it" is not the same as "the side does not cover
    /// it", and [`crate::domination`] may not read the first as the second.
    /// `LAN-137`.
    ///
    /// # What counts as a proof
    ///
    /// A strictly larger polynomial degree in one variable. Let that variable
    /// grow with every other held fixed: this monomial then grows like a
    /// strictly higher power of it than any monomial of `those` does, and no
    /// logarithmic factor closes a gap between powers. That settles it
    /// whatever the rest of the exponents are.
    ///
    /// The test is restricted to [`Atom::Var`] on purpose. A larger
    /// *logarithmic* degree proves nothing on its own, because a polynomial
    /// factor elsewhere can outweigh it: `n * log^3 n` has the larger
    /// logarithmic degree against `n^2` and is dominated by it.
    ///
    /// Returning `false` is a refusal and never a claim of coverage. The
    /// complete test is polytope containment - whether this monomial's
    /// exponent vector lies under a convex combination of theirs - which
    /// `LAN-137` carries.
    #[must_use]
    pub fn escapes(&self, those: &[Self]) -> bool {
        // Nothing to hide behind: with one monomial, or none, "no member
        // covers it" already is "the side does not cover it".
        if those.len() <= 1 {
            return true;
        }

        self.factors
            .iter()
            .filter(|(atom, _)| matches!(atom, Atom::Var(_)))
            .any(|(atom, mine)| {
                those.iter().all(|that| {
                    that.factors.get(atom).copied().unwrap_or(0) < *mine
                })
            })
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

/// Compares the exponential factors of two monomials.
///
/// Both maps are non-empty: a monomial with no exponential factor is in a
/// lower stratum and was settled before this was reached. Every argument also
/// *grows* - [`crate::expansion`] folds a transcendental over a constant-class
/// argument into a constant monomial, so a surviving [`Atom::Exp`] has an
/// argument that tends to infinity. Both facts are load bearing below.
///
/// # The two shapes this decides
///
/// **One exponent, any number of bases.** `prod bi^(ki*x)` is `(prod bi^ki)^x`,
/// so two such sides are `P^x` against `Q^x`, and `(P/Q)^x` tends to infinity
/// exactly when `P > Q`. The comparison is therefore between two integers, and
/// is exact: `3^n` beats `2^n`, `4^n` beats `3^n`, and `2^n * 2^n` equals
/// `4^n`. Comparing `k*log b` against `k'*log b'` directly would mean
/// floating-point logarithms and an answer that depended on rounding.
///
/// **One exponential each, different exponents.** `b^(k*x)` against
/// `b'^(k'*y)` has logarithm `k*x*log b - k'*y*log b'`, so the bases and the
/// multiplicities drop out only if `x/y` tends to infinity on *every* path -
/// and that is a much stronger condition than [`crate::Comparison::Dominates`],
/// which means "covers and is not covered". `n+m` dominates `n` in that sense
/// and `(n+m)/n` tends to 1 with `m` held fixed, which is why `2^(n+m)`
/// against `3^n` is incomparable and not a win for the left. See
/// [`outgrows`] for the condition actually used.
///
/// Anything else refuses. See [`UnknownReason::ExponentsUndecided`].
fn compare_exponentials(
    left: &BTreeMap<&Atom, u64>,
    right: &BTreeMap<&Atom, u64>,
    budget: ExpansionBudget,
) -> MonomialOrder {
    if shared_argument(left, right).is_some() {
        return match (magnitude(left), magnitude(right)) {
            (Some(here), Some(there)) => match here.cmp(&there) {
                std::cmp::Ordering::Greater => MonomialOrder::Dominates,
                std::cmp::Ordering::Less => MonomialOrder::DominatedBy,
                // Reached when two different factorisations meet, as `2^n *
                // 2^n` and `4^n` do. The maps differ, the quantities do not.
                std::cmp::Ordering::Equal => MonomialOrder::Equal,
            },
            _ => MonomialOrder::Undecided(UnknownReason::ExponentialMagnitudeOverflow),
        };
    }

    match (sole(left), sole(right)) {
        (Some(here), Some(there)) => compare_exponents(here, there, budget),
        _ => MonomialOrder::Undecided(UnknownReason::ExponentsUndecided),
    }
}

/// The one argument every exponential on both sides is over, if there is one.
fn shared_argument<'a>(
    left: &BTreeMap<&'a Atom, u64>,
    right: &BTreeMap<&'a Atom, u64>,
) -> Option<&'a CanonicalKey> {
    let mut shared: Option<&CanonicalKey> = None;
    for atom in left.keys().chain(right.keys()) {
        let Atom::Exp { arg, .. } = atom else {
            return None;
        };
        match shared {
            None => shared = Some(arg),
            Some(seen) if seen == arg => {}
            Some(_) => return None,
        }
    }
    shared
}

/// `prod base^times` over one side, or `None` on overflow.
///
/// `u128` rather than `u64` because a declared `(2^n)^64` is within the
/// frontend's exponent limit and `2^64` is not a `u64`. Overflow refuses; see
/// [`UnknownReason::ExponentialMagnitudeOverflow`].
fn magnitude(degrees: &BTreeMap<&Atom, u64>) -> Option<u128> {
    let mut product: u128 = 1;
    for (atom, times) in degrees {
        let Atom::Exp { base, .. } = atom else {
            return None;
        };
        let power = u128::from(base.get()).checked_pow(u32::try_from(*times).ok()?)?;
        product = product.checked_mul(power)?;
    }
    Some(product)
}

/// The single exponential factor of a side, if it has exactly one.
///
/// The multiplicity is dropped, which is sound only because [`outgrows`]
/// requires `x/y` to be unbounded on every path - a ratio no constant factor
/// can close. A weaker condition on the exponents would make the
/// multiplicities and the bases load bearing again.
fn sole<'a>(degrees: &BTreeMap<&'a Atom, u64>) -> Option<&'a CanonicalKey> {
    let mut found = degrees.keys();
    let first = found.next()?;
    if found.next().is_some() {
        return None;
    }
    match first {
        Atom::Exp { arg, .. } => Some(arg),
        Atom::Var(_) | Atom::Log { .. } => None,
    }
}

/// Compares two exponentials by their exponents.
///
/// Decides only when one exponent *outgrows* the other in the sense
/// [`outgrows`] defines, which is strictly stronger than the comparator's own
/// `Dominates`. Everything else refuses, including the case where the two
/// exponents are incomparable: that reading would rest on
/// [`crate::domination`]'s coverage test, which asks whether a single monomial
/// covers another and so reports some genuinely dominated pairs as
/// incomparable. Inheriting that into a *proved* negative result on
/// exponentials would turn an incompleteness into a wrong answer.
fn compare_exponents(
    left: &CanonicalKey,
    right: &CanonicalKey,
    budget: ExpansionBudget,
) -> MonomialOrder {
    // Nesting is bounded here rather than by `MAX_DEPTH`, which caps the chain
    // and not the branching; see [`ExpansionBudget::recursion`].
    let Some(inner) = budget.descend() else {
        return MonomialOrder::Undecided(UnknownReason::ExponentNestingTooDeep);
    };

    let (Ok(left), Ok(right)) = (
        crate::expansion::expand(left.bound(), inner),
        crate::expansion::expand(right.bound(), inner),
    ) else {
        return MonomialOrder::Undecided(UnknownReason::ExponentsUndecided);
    };

    // One monomial a side. A sum of monomials is the shape that breaks the
    // rule: `n + m` is not a fixed multiple of `n`, so `2^(n+m)` against
    // `3^n` turns on the bases after all.
    let ([left], [right]) = (left.as_slice(), right.as_slice()) else {
        return MonomialOrder::Undecided(UnknownReason::ExponentsUndecided);
    };

    match (outgrows(left, right), outgrows(right, left)) {
        (true, false) => MonomialOrder::Dominates,
        (false, true) => MonomialOrder::DominatedBy,
        // Equal exponents of the same shape are the interesting half of this:
        // `2^(2n)` against `2^n` *is* `4^n` against `2^n` and does dominate,
        // and the constant factor that says so is the one thing this
        // comparator discards. Identical exponents never reach here - they are
        // compared by their bases, exactly - so this is the case where the
        // quantities may differ and nothing here can tell.
        _ if left == right => {
            MonomialOrder::Undecided(UnknownReason::ExponentsOnlyAsymptoticallyEqual)
        }
        _ => MonomialOrder::Undecided(UnknownReason::ExponentsUndecided),
    }
}

/// Whether `left / right` is unbounded on **every** path to infinity.
///
/// The test is that `left`'s exponent exceeds `right`'s for every atom either
/// one mentions. Then `left / right` is a product of atoms with every exponent
/// at least one, so it is at least `1` everywhere and grows without bound as
/// soon as any variable does - whichever variable that is.
///
/// # Why "dominates" is not enough
///
/// `n^2 * m` dominates `n^2`: the exponents are componentwise no smaller and
/// strictly larger in `m`. But hold `m` at one and the ratio is `1`, so
/// `2^(n^2*m)` against `3^(n^2)` collapses to `2^(n^2)` against `3^(n^2)`,
/// which the right wins. Requiring *every* exponent to be strictly larger -
/// `m` included, where `n^2` has exponent zero - rejects that pair, and keeps
/// `n^2` against `n`, where the ratio is `n` and nothing can hold it down.
fn outgrows(left: &Monomial, right: &Monomial) -> bool {
    left.factors
        .keys()
        .chain(right.factors.keys())
        .all(|atom| {
            let here = left.factors.get(atom).copied().unwrap_or(0);
            let there = right.factors.get(atom).copied().unwrap_or(0);
            here > there
        })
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
