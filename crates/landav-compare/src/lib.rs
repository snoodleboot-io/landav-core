//! `landav-compare` - the asymptotic comparator (`F-018`).
//!
//! Decides whether one cost bound dominates another, or proves that neither
//! does. `landav-bound` deliberately answers neither question: a `<` between
//! two symbolic bounds reads as "tighter", which is semantic domination, so
//! [`Bound`](landav_bound::Bound) implements no ordering and the decision
//! lives here instead.
//!
//! # Why a separate crate
//!
//! `landav-bound` describes itself as the one genuinely irreversible decision
//! in M0: every downstream consumer, every cache key and the hosted platform's
//! ingest are typed against its surface. The machinery below - an expansion
//! pass, an exponent geometry, a four-valued answer - is a lot of new surface,
//! and none of it needs to live in the crate that is frozen. It also keeps two
//! readings of `<=` from sharing a namespace: in `landav-bound` every operator
//! is **pointwise** and `omega` is a lattice top, while here the comparison is
//! up to `Theta` and constant factors are discarded.
//!
//! # The four stages
//!
//! 1. **`omega` first.** A bound carrying `omega` established no finite bound,
//!    so it is the top and no finite bound dominates it. Settled before any
//!    expansion.
//! 2. **Expansion** ([`expand`]) to the monomials a side is the maximum of,
//!    under an [`ExpansionBudget`]. This runs *against* the normaliser, which
//!    produces the factored form on purpose, and it is the one stage that can
//!    blow up - hence the budget, and hence a refusal rather than a truncation
//!    when it does.
//! 3. **Stratification** ([`HardyLevel`]) - exponential beats polynomial beats
//!    polylog beats constant, whatever the exponents. This settles `2^n`
//!    against `n^1000` with no arithmetic.
//! 4. **Componentwise exponents** within a stratum, polynomial degrees before
//!    logarithmic ones. Mixed degrees are *incomparable*, and the pair that
//!    crosses is kept as a [`Witness`].
//!
//! # The answer has four values, not three
//!
//! [`Comparison`] separates **`Incomparable`**, a proved negative result, from
//! **`Unknown`**, a refusal. `n*m^2` and `n^2*m` are the first; a bound too
//! deeply factored for the budget is the second. A contract check
//! (`F-014`) reports a violation on the first and must fail closed on the
//! second, so collapsing them would be the same mistake as printing
//! `inconclusive` as a clean run.
//!
//! ```
//! use landav_bound::Bound;
//! use landav_compare::{Comparison, compare};
//!
//! let n = Bound::var("n");
//! let quadratic = Bound::prod([n.clone(), n.clone()]);
//!
//! // A declared `n^2` covers a derived `n`.
//! assert!(compare(&quadratic, &n).left_covers_right());
//! // And a declared `n` does not cover a derived `n^2`.
//! assert_eq!(compare(&n, &quadratic), Comparison::DominatedBy);
//! ```

#![forbid(unsafe_code)]

pub mod atom;
pub mod canonical_key;
pub mod comparison;
pub mod domination;
pub mod expansion;
pub mod expansion_budget;
pub mod growth;
pub mod hardy_level;
pub mod hull;
pub mod monomial;
pub mod monomial_order;
pub mod rate;
pub mod unknown_reason;
pub mod witness;

pub use crate::{
    atom::Atom,
    canonical_key::CanonicalKey,
    comparison::Comparison,
    domination::{compare, compare_with},
    expansion::{Expanded, expand},
    expansion_budget::ExpansionBudget,
    growth::{Growth, growth},
    hardy_level::HardyLevel,
    monomial::{Monomial, RateOrder},
    monomial_order::MonomialOrder,
    rate::Rate,
    unknown_reason::UnknownReason,
    witness::Witness,
};
