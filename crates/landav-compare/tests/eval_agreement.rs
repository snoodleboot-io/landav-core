//! LAN-143: every coverage claim the comparator makes, checked against
//! `Bound::eval`.
//!
//! # Why this exists
//!
//! The comparator's rules are each individually defensible and have twice been
//! wrong in combination, in a way no reading of them caught. `LAN-140` added a
//! readability gate to stop the per-variable rates being computed from a
//! logarithm's syntactic nesting depth, which could be a fiction - and the
//! gate then suppressed the rates on *every* monomial carrying a nested
//! logarithm, which is exactly where the stratum test most needs them. The
//! result was a false pass: `2^n` was reported as covering `m * log(log n)`,
//! which with `n` held at 16 is a constant 65536 against a quantity that
//! passes it at `m = 65536`. Both the comparator suite and the workspace suite
//! were green.
//!
//! So this sweeps every ordered pair of a pool of bounds, and for every pair
//! the comparator says one side *covers* the other, walks several rays with
//! `Bound::eval` and fails if the covered side's ratio to the coverer runs
//! away. That is the direction that matters: a false pass means a `@cost`
//! contract reported as honoured when it is broken.
//!
//! It is a necessary condition and not a sufficient one - `eval` saturates at
//! `omega`, the grid is finite, and a slow divergence such as
//! `log n / log m` is below the threshold. A clean run is evidence, not proof.
//! The incomparability claims are reported for reading rather than asserted,
//! because the detector's misses there are its own and not the comparator's.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::cast_precision_loss
)]

use landav_bound::{Base, Bound, Nat, TotalValuation, VarId};
use landav_compare::{Comparison, compare};

fn b(k: u32) -> Base {
    Base::new(k).unwrap()
}

/// `x` at `n = nv`, `m = mv`, or `None` if it saturated to `omega`.
fn at(x: &Bound, nv: u64, mv: u64) -> Option<f64> {
    let val = TotalValuation::with_default(
        [
            (VarId::new("n"), Nat::Fin(nv)),
            (VarId::new("m"), Nat::Fin(mv)),
        ]
        .into_iter()
        .collect(),
        Nat::OMEGA,
    );
    match x.eval(&val) {
        Nat::Fin(k) => Some(k as f64),
        Nat::Omega => None,
    }
}

/// A named growth path: `t` to the valuation to evaluate at.
type Ray = (&'static str, fn(u64) -> (u64, u64));

/// The rays walked: a growth path for one variable with the other held, plus
/// the diagonal. Holding a variable is what catches a rule that read two
/// sides' levels in different variables.
fn rays() -> Vec<Ray> {
    vec![
        ("n grows, m=2", |t| (t, 2)),
        ("n grows, m=16", |t| (t, 16)),
        ("m grows, n=2", |t| (2, t)),
        ("m grows, n=16", |t| (16, t)),
        ("both grow", |t| (t, t)),
        // Unequal speeds, for `LAN-137`: a term outside the hull of a
        // maximum's arms can escape along a ray the diagonal misses.
        ("m = n^2", |t| (t, t * t)),
        ("n = m^2", |t| (t * t, t)),
    ]
}

/// Whether `top / bottom` looks unbounded along `ray`: the ratio at the last
/// usable point is more than 2.5x the ratio at the first, and still rising.
///
/// The walk stops at the first point either side saturates to `omega`, which
/// is what keeps an exponential from ending the ray at once.
fn ratio_grows(top: &Bound, bottom: &Bound, ray: fn(u64) -> (u64, u64)) -> bool {
    let mut seen: Vec<f64> = Vec::new();
    for t in [3u64, 4, 6, 8, 12, 16, 24, 32, 48, 63] {
        let (nv, mv) = ray(t);
        let (Some(high), Some(low)) = (at(top, nv, mv), at(bottom, nv, mv)) else {
            break;
        };
        if low <= 0.0 {
            continue;
        }
        seen.push(high / low);
    }
    if seen.len() < 3 {
        return false;
    }
    let first = seen[0];
    let last = seen[seen.len() - 1];
    last > first * 2.5 && last > seen[seen.len() - 2]
}

fn pool() -> Vec<(&'static str, Bound)> {
    let n = Bound::var("n");
    let m = Bound::var("m");
    let log = |x: &Bound| Bound::log(b(2), x.clone());
    let exp = |x: &Bound| Bound::pow(b(2), x.clone());
    let nm = Bound::prod([n.clone(), m.clone()]);
    let pow = |x: &Bound, k: usize| Bound::prod(std::iter::repeat_n(x.clone(), k));
    vec![
        ("1", Bound::one()),
        ("n", n.clone()),
        ("m", m.clone()),
        ("n^2", Bound::prod([n.clone(), n.clone()])),
        ("n*m", nm.clone()),
        ("log n", log(&n)),
        ("log m", log(&m)),
        ("loglog n", log(&log(&n))),
        ("loglog m", log(&log(&m))),
        ("n log n", Bound::prod([n.clone(), log(&n)])),
        ("m loglog n", Bound::prod([m.clone(), log(&log(&n))])),
        ("n loglog m", Bound::prod([n.clone(), log(&log(&m))])),
        ("log(n*m)", log(&nm)),
        ("loglog(n*m)", log(&log(&nm))),
        ("log(2^n * m)", log(&Bound::prod([exp(&n), m.clone()]))),
        (
            "loglog(2^n * m)",
            log(&log(&Bound::prod([exp(&n), m.clone()]))),
        ),
        ("loglog(2^n)", log(&log(&exp(&n)))),
        ("logloglog(2^n)", log(&log(&log(&exp(&n))))),
        (
            "m*logloglog(2^n)",
            Bound::prod([m.clone(), log(&log(&log(&exp(&n))))]),
        ),
        ("log n * loglog n", Bound::prod([log(&n), log(&log(&n))])),
        (
            "max(log n, loglog m)",
            Bound::max_of([log(&n), log(&log(&m))]),
        ),
        ("log n + m", Bound::sum([log(&n), m.clone()])),
        ("2^n", exp(&n)),
        ("2^n * m", Bound::prod([exp(&n), m.clone()])),
        // `LAN-137`: maxima whose arms cover a term only together, and the
        // terms on and just off the segment between them.
        //
        // Not here: an arm that is a large constant at the held value, such as
        // `n^2 + m^2` or `max(n, log^4 m)` at `m = 16`. Against `n` the ratio
        // climbs from `3/256` towards `1` inside the walk and reads as a run
        // away though it is bounded by one - a miss of the detector's, which
        // fails every coverage claim beside such an arm, right or wrong.
        ("n^3", pow(&n, 3)),
        ("n^2*m", Bound::prod([pow(&n, 2), m.clone()])),
        ("n^2*m^2", Bound::prod([pow(&n, 2), pow(&m, 2)])),
        ("max(n^2, m^2)", Bound::max_of([pow(&n, 2), pow(&m, 2)])),
        ("max(n^3, m^3)", Bound::max_of([pow(&n, 3), pow(&m, 3)])),
        (
            "max(n^3, n*m^2)",
            Bound::max_of([pow(&n, 3), Bound::prod([n.clone(), pow(&m, 2)])]),
        ),
        ("log n * log m", Bound::prod([log(&n), log(&m)])),
        (
            "max(log^2 n, log^2 m)",
            Bound::max_of([pow(&log(&n), 2), pow(&log(&m), 2)]),
        ),
    ]
}

#[test]
fn no_coverage_claim_is_contradicted_by_eval() {
    let pool = pool();
    let mut contradicted = Vec::new();
    let mut undetected = 0usize;
    let mut decided = 0usize;

    for (left_name, left) in &pool {
        for (right_name, right) in &pool {
            let verdict = compare(left, right);
            // The two sides of a coverage claim: `(coverer, covered)`.
            let claim = match &verdict {
                Comparison::Dominates | Comparison::Equal => Some((left, right)),
                Comparison::DominatedBy => Some((right, left)),
                Comparison::Incomparable(_) => None,
                Comparison::Unknown(_) => continue,
            };
            decided += 1;

            match claim {
                Some((coverer, covered)) => {
                    for (ray_name, ray) in rays() {
                        if ratio_grows(covered, coverer, ray) {
                            contradicted.push(format!(
                                "{left_name} vs {right_name}: {verdict:?}, \
                                 but the covered side runs away along {ray_name}"
                            ));
                        }
                    }
                }
                None => {
                    // Incomparability needs a ray each way. Counted, not
                    // asserted: a miss here is the detector's.
                    let left_wins = rays().iter().any(|(_, r)| ratio_grows(left, right, *r));
                    let right_wins = rays().iter().any(|(_, r)| ratio_grows(right, left, *r));
                    if !(left_wins && right_wins) {
                        undetected += 1;
                    }
                }
            }
        }
    }

    println!(
        "{decided} decided pairs of {}; {undetected} incomparability claims \
         the rays did not confirm either way",
        pool.len() * pool.len()
    );
    assert!(
        contradicted.is_empty(),
        "{} coverage claims contradicted by eval:\n  {}",
        contradicted.len(),
        contradicted.join("\n  ")
    );
}

#[test]
fn an_exponential_does_not_cover_a_polynomial_times_a_nested_logarithm() {
    // The false pass the sweep above found, which is the `LAN-140` readability
    // gate's own: the gate suppressed the per-variable rates on any monomial
    // carrying a nested logarithm, and the stratum test then separated an
    // `Exponential` left side from a `Polynomial` right side on levels read in
    // different variables.
    //
    // With `n` held at 16, `2^n` is the constant 65536 and `m * log(log n)` is
    // `2m`, which passes it at `m = 32768`. `Bound::eval`, n = 16:
    //
    // | `m` | `2^n` | `m * log(log n)` |
    // | -- | -- | -- |
    // | 4 | 65536 | 8 |
    // | 1024 | 65536 | 2048 |
    // | 65536 | 65536 | 131072 |
    //
    // Never released - `LAN-140` and this fix are both unlanded work on the
    // same branch - but green against the comparator suite, the workspace
    // suite and a hand probe. `LAN-143`.
    let n = Bound::var("n");
    let m = Bound::var("m");
    let log = |x: &Bound| Bound::log(b(2), x.clone());

    let left = Bound::pow(b(2), n.clone());
    let right = Bound::prod([m.clone(), log(&log(&n))]);

    let verdict = compare(&left, &right);
    assert!(
        matches!(verdict, Comparison::Incomparable(_)),
        "{verdict:?}"
    );
    assert!(!verdict.left_covers_right());

    // The polynomial stratum is no safer: `n^2` against `m * log(log n)` is
    // the same shape one level down.
    let squared = Bound::prod([n.clone(), n.clone()]);
    assert!(!compare(&squared, &right).left_covers_right());
}
