//! [`Monomial`] - a product of atoms, compared asymptotically.

use std::collections::BTreeMap;

use landav_bound::VarId;

use crate::atom::Atom;
use crate::canonical_key::CanonicalKey;
use crate::expansion_budget::ExpansionBudget;
use crate::hardy_level::HardyLevel;
use crate::monomial_order::MonomialOrder;
use crate::rate::Rate;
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
        let verdict = self.compare_by_level(other, budget);

        // The rates are read off the atoms, so they mean nothing on a
        // monomial carrying an atom whose growth this crate cannot read. A
        // nested logarithm is counted by its *syntactic* depth, and expansion
        // cancels `log(b^x)` only where that identity reaches - so
        // `log(log(2^n * k))` is recorded two deep when it grows like one. The
        // rates then reported a variable each side beat the other in, which is
        // this function's strongest claim, built on a number that was a
        // fiction: `k * log(log(log(2^n)))` is exactly `k` times `log(log n)`
        // and was reported incomparable to it. `LAN-140`.
        //
        // `Monomial::refusal` already names exactly this fragment, and it is
        // the gate.
        if self.refusal().or_else(|| other.refusal()).is_some() {
            return verdict;
        }

        // Reconciled against the per-variable rates, because every arm of
        // `compare_by_level` decides on one Hardy level and never looks below
        // it. See `Self::rate_order`. `LAN-140`.
        match self.rate_order(other) {
            // Each side beats the other in a variable of its own, which is a
            // proof that neither covers the other whatever the levels said.
            RateOrder::Mixed => MonomialOrder::Incomparable,
            // The rates agree with a decided verdict, or have nothing to say,
            // so the level comparison stands. `Same` is the ordinary case -
            // two polynomials in the same variables - and it is what leaves
            // `4^n` against `2^n` to the arithmetic that knows the bases.
            RateOrder::Same | RateOrder::Unknown => verdict,
            // The rates order the pair. They may only confirm a decided
            // verdict, never replace one: a refusal stays a refusal, and a
            // verdict the rates contradict outright is a disagreement between
            // two sound-looking rules, which is not a thing to publish.
            RateOrder::Greater => confirm(verdict, MonomialOrder::Dominates),
            RateOrder::Less => confirm(verdict, MonomialOrder::DominatedBy),
        }
    }

    /// The level-by-level comparison, which [`Monomial::compare`] vets before
    /// publishing.
    fn compare_by_level(&self, other: &Self, budget: ExpansionBudget) -> MonomialOrder {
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
    /// A variable in which this monomial's [`Rate`] is strictly greater than
    /// **every** member's. Let that variable grow with the rest held fixed:
    /// this monomial then outgrows each of them, so it outgrows their maximum,
    /// which is the side's growth.
    ///
    /// Comparing rates and not raw exponents is what makes the witness
    /// general enough. The first version of this test looked only at
    /// [`Atom::Var`] degrees, because a larger *logarithmic* degree proves
    /// nothing by itself - `n * log^3 n` has the larger logarithmic degree
    /// against `n^2` and is dominated by it. A rate already encodes that: in
    /// `n` those two are `(poly 1, log 3)` against `(poly 2)`, and the
    /// polynomial component decides before the logarithmic one is read, so
    /// the rate is *not* greater and no witness is offered.
    ///
    /// What the restriction did cost was the cases where a logarithm is the
    /// whole of the growth. `log m` against `max(1, n)` escapes - `m` is free
    /// and nothing on the other side mentions it - and had no witness at all,
    /// because `log m` has no variable degree. That is not a corner case: it
    /// is what a declared `log(n*m)` expands into.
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

        // A rate is only a proof where every atom's growth can be read; see
        // the gate in [`Monomial::compare`]. Without this, `log n` was proved
        // to escape a side holding `log(log(2^n * k))`, which is itself
        // `Theta(log n)`. `LAN-140`.
        if self.refusal().is_some() || those.iter().any(|that| that.refusal().is_some()) {
            return false;
        }

        let mine = self.rates();
        let theirs: Vec<BTreeMap<VarId, Rate>> = those.iter().map(Self::rates).collect();

        mine.iter().any(|(var, rate)| {
            theirs.iter().all(|that| {
                let there = that.get(var).cloned().unwrap_or_default();
                // `Some(Greater)` and not `!= Some(Less)`: `Rate` answers
                // `None` where it declines to say, and a declined comparison
                // is not a proof.
                rate.partial_cmp_in(&there) == Some(std::cmp::Ordering::Greater)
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

    /// How fast this monomial grows in each variable it mentions.
    ///
    /// See [`Rate`] for what the components mean. The map omits a variable
    /// the monomial does not mention, and an absent variable's rate is
    /// [`Rate::default`] - the constant rate - which is what makes a
    /// componentwise comparison over the union of two maps well defined.
    #[must_use]
    pub fn rates(&self) -> BTreeMap<VarId, Rate> {
        let mut rates: BTreeMap<VarId, Rate> = BTreeMap::new();
        for (atom, times) in &self.factors {
            for var in atom.vars() {
                let rate = rates.entry(var).or_default();
                match atom {
                    Atom::Var(_) => rate.with_polynomial(*times),
                    Atom::Log { .. } => rate.with_logarithmic(atom.log_depth(), *times),
                    Atom::Exp { .. } => rate.with_exponential(),
                }
            }
        }
        rates
    }

    /// How `self` stands to `other` variable by variable.
    ///
    /// # What this is for
    ///
    /// [`Monomial::compare`] decides on per-level degree maps and returns on
    /// the first level that differs, which never looks below the level that
    /// decided - so a variable appearing only at a lower level on the losing
    /// side was never consulted. `n^5` against `log m` returns at the
    /// polynomial level having never seen the `log m`, and `log m` cannot be
    /// covered because `m` grows while `n` stays put. `2^n * log m` covered
    /// `m^100` the same way. `LAN-140`.
    ///
    /// This compares the two the way the levels cannot: with every other
    /// variable held fixed, one variable at a time.
    ///
    /// # Why `Mixed` is a proof and not a refusal
    ///
    /// A variable in which `self` grows strictly faster is a path -
    /// `v -> infinity` with the rest pinned - along which `other` cannot
    /// cover `self`. A variable in which `other` grows strictly faster is the
    /// same thing the other way round. Both at once is therefore a *proved*
    /// negative: neither covers the other.
    ///
    /// `Unknown` is where [`Rate`] declines, which is exactly where two
    /// exponentials in one variable differ only in what sits beside them -
    /// there the bases decide and a rate does not carry them. Those fall
    /// through to the exponential arithmetic below, which does.
    #[must_use]
    pub fn rate_order(&self, other: &Self) -> RateOrder {
        let mine = self.rates();
        let theirs = other.rates();

        let mut greater = false;
        let mut less = false;
        for var in mine.keys().chain(theirs.keys()) {
            let here = mine.get(var).cloned().unwrap_or_default();
            let there = theirs.get(var).cloned().unwrap_or_default();
            match here.partial_cmp_in(&there) {
                None => return RateOrder::Unknown,
                Some(std::cmp::Ordering::Greater) => greater = true,
                Some(std::cmp::Ordering::Less) => less = true,
                Some(std::cmp::Ordering::Equal) => {}
            }
        }

        match (greater, less) {
            (true, true) => RateOrder::Mixed,
            (true, false) => RateOrder::Greater,
            (false, true) => RateOrder::Less,
            (false, false) => RateOrder::Same,
        }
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

/// `verdict` if the rates agree with it, a refusal if they contradict it.
///
/// An *ordering* found by the rates may only confirm a decided verdict, never
/// replace one, so a refusal stays a refusal here. `Mixed` is deliberately not
/// routed through this function: a variable in which each side beats the other
/// is a proof in its own right and publishes `Incomparable` even where the
/// levels refused, which is how `2^v * w` against `4^v * k` is answered at
/// all. What keeps that honest is not this function but the readability gate
/// in [`Monomial::compare`] - the rates are consulted only where every atom's
/// growth can be read.
fn confirm(verdict: MonomialOrder, rates_say: MonomialOrder) -> MonomialOrder {
    match verdict {
        ref decided if *decided == rates_say => verdict,
        // The rates found a strict ordering where the levels found none, or
        // found the opposite one. Either way two rules disagree.
        MonomialOrder::Equal
        | MonomialOrder::Dominates
        | MonomialOrder::DominatedBy
        | MonomialOrder::Incomparable => {
            MonomialOrder::Undecided(UnknownReason::GrowthOverlooked)
        }
        MonomialOrder::Undecided(why) => MonomialOrder::Undecided(why),
    }
}

/// How two monomials stand variable by variable. See
/// [`Monomial::rate_order`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RateOrder {
    /// Every variable agrees.
    Same,
    /// `self` grows at least as fast everywhere, and faster somewhere.
    Greater,
    /// `other` grows at least as fast everywhere, and faster somewhere.
    Less,
    /// Each grows faster than the other in some variable.
    Mixed,
    /// A variable in which [`Rate`] declines to say.
    Unknown,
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
