//! [`Atom`] - one irreducible factor of a monomial.

use landav_bound::{Base, VarId};

use crate::canonical_key::CanonicalKey;

/// A factor a monomial is a product of.
///
/// # Why a logarithm keeps no base
///
/// `log_2(n)` and `log_3(n)` differ by the constant factor `log_2(3)`, so they
/// are the same growth class and an asymptotic comparator must not tell them
/// apart. Keeping the base in the key would split one atom into as many atoms
/// as there are bases in the program, and `log_2(n) * log_3(n)` would then read
/// as two distinct factors rather than as `log^2(n)`. So the base is dropped
/// here, on purpose, and the type says so.
///
/// An exponential keeps its base, because `2^n` and `3^n` are *not* the same
/// class.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Atom {
    /// An input-size variable.
    Var(VarId),
    /// `log(arg)`, to within a constant factor. See the note above on bases.
    Log {
        /// What is being taken the logarithm of.
        arg: CanonicalKey,
    },
    /// `base ^ arg`.
    Exp {
        /// The base, which here is significant.
        base: Base,
        /// The exponent.
        arg: CanonicalKey,
    },
}

impl Atom {
    /// Which stratum a single factor of this kind puts a monomial in.
    #[must_use]
    pub const fn level(&self) -> crate::hardy_level::HardyLevel {
        use crate::hardy_level::HardyLevel;

        match self {
            Self::Var(_) => HardyLevel::Polynomial,
            Self::Log { .. } => HardyLevel::Polylog,
            Self::Exp { .. } => HardyLevel::Exponential,
        }
    }
}
