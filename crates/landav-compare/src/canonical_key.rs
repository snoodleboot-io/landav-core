//! [`CanonicalKey`] - a [`Bound`] usable as a map key, without giving `Bound`
//! an order it must not have.

use std::cmp::Ordering;

use landav_bound::{Bound, Canonical};

/// A [`Bound`] wrapped so it can key a `BTreeMap`.
///
/// # Why this exists rather than `impl Ord for Bound`
///
/// `landav-bound` refuses `Ord` on [`Bound`] deliberately: a `<` between two
/// symbolic bounds reads as "tighter", which is semantic domination - the very
/// question this crate answers, and one no derived comparison could answer
/// correctly. Its module documentation calls that out as structural decision
/// 2, and the total order canonicalisation needs lives behind
/// [`Canonical::canonical_cmp`] under a name that cannot be misread.
///
/// Grouping monomial factors needs *an* order, and it does not care which, so
/// long as it is total and deterministic. This newtype takes the canonical one
/// and keeps it local: the order lives on the key type, where it means "a
/// deterministic place in a map", and never on `Bound`, where it would mean
/// something false.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonicalKey(Bound);

impl CanonicalKey {
    /// Wraps a bound for use as a key.
    #[must_use]
    pub const fn new(bound: Bound) -> Self {
        Self(bound)
    }

    /// The bound back.
    #[must_use]
    pub const fn bound(&self) -> &Bound {
        &self.0
    }
}

impl Ord for CanonicalKey {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.canonical_cmp(&other.0)
    }
}

impl PartialOrd for CanonicalKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
