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
///
/// # Why a logarithm holds a depth and a variable rather than a bound
///
/// It held a whole [`landav_bound::Bound`], and its nesting depth was then
/// read back off that bound's *syntax* by counting `Trans { kind: Log }`
/// layers. Depth is a growth rate - see [`crate::Rate`] - so a syntactic count
/// is only right where the syntax is normalised all the way down, and
/// expansion could not always get there: `log(log(2^n * k))` is
/// `log(n + log k)`, which grows like **one** logarithm, and was counted as
/// two because the power sat inside a product where the `log(b^x)` identity
/// did not reach. The comparator acted on the fiction, and a readability gate
/// had to stand in front of every rule that read a depth. `LAN-143`.
///
/// Holding `log^depth(var)` instead makes the depth the thing itself rather
/// than a reading of something else, and it makes the normalisation
/// [`crate::expansion`] performs unrepresentable to get wrong: there is no way
/// to spell an atom whose argument is a compound bound, so there is no state
/// in which a rate is computed from one. That is also why no
/// `LogArgumentUndecided` refusal survives - it named a monomial that can no
/// longer be built.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Atom {
    /// An input-size variable.
    Var(VarId),
    /// `log^depth(var)`, to within a constant factor. See the notes above on
    /// bases and on why this is not a bound.
    Log {
        /// How many logarithms, nested: 1 is `log v`, 2 is `log(log v)`.
        /// Never zero - a zero-deep logarithm is the variable itself.
        depth: u32,
        /// The variable at the bottom of the nest.
        var: VarId,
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
    /// `log^depth(var)`, with `depth` clamped away from zero.
    ///
    /// A zero-deep logarithm is the variable itself and this constructor is
    /// never called with one; clamping rather than asserting keeps the type's
    /// invariant total, and `Atom::Var` is the right way to say that anyway.
    #[must_use]
    pub const fn log(depth: u32, var: VarId) -> Self {
        Self::Log {
            depth: if depth == 0 { 1 } else { depth },
            var,
        }
    }

    /// How many logarithms this atom is, nested: `log n` is 1 and
    /// `log(log n)` is 2. Zero for anything that is not a logarithm.
    ///
    /// Depth matters because `log(log n)` is a logarithmic factor in `n` and so
    /// is `log n`, yet no power of the first reaches the second. A comparison
    /// that summed them into one logarithmic degree would make
    /// `(log log n)^2` outrank `log n`. See [`crate::Rate`].
    #[must_use]
    pub const fn log_depth(&self) -> u32 {
        match self {
            Self::Log { depth, .. } => *depth,
            Self::Var(_) | Self::Exp { .. } => 0,
        }
    }

    /// Which variables this atom's growth depends on.
    ///
    /// For a variable, itself. For a logarithm, the one variable at the bottom
    /// of its nest - `log(n * m)` is `log n + log m`, so expansion has already
    /// split it into one atom per variable. For an exponential, every variable
    /// of its exponent: `2^(n * m)` is exponential in each.
    #[must_use]
    pub fn vars(&self) -> Vec<VarId> {
        match self {
            Self::Var(var) | Self::Log { var, .. } => vec![var.clone()],
            Self::Exp { arg, .. } => arg.bound().vars(),
        }
    }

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

#[cfg(test)]
mod tests {
    use super::Atom;
    use landav_bound::VarId;

    #[test]
    fn a_variable_is_no_logarithms_deep() {
        assert_eq!(Atom::Var(VarId::new("n")).log_depth(), 0);
    }

    #[test]
    fn a_logarithm_is_as_deep_as_it_was_built() {
        assert_eq!(Atom::log(1, VarId::new("n")).log_depth(), 1);
        assert_eq!(Atom::log(7, VarId::new("n")).log_depth(), 7);
    }

    #[test]
    fn a_zero_deep_logarithm_is_not_representable() {
        // A zero-deep logarithm is the variable itself, and `Atom::Var` is
        // how to say that. Clamping keeps the invariant total rather than
        // making the constructor fallible for a case no caller has.
        assert_eq!(Atom::log(0, VarId::new("n")).log_depth(), 1);
    }

    #[test]
    fn a_logarithm_depends_on_the_variable_at_the_bottom_of_its_nest() {
        assert_eq!(
            Atom::log(3, VarId::new("n")).vars(),
            vec![VarId::new("n")]
        );
    }
}
