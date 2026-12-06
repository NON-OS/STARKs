// NONOS Operating System (AGPL-3.0-or-later)
//! The calculator reproduces every figure docs/12-soundness.md publishes for
//! the deployed points, to the tenth of a bit it prints them at.

use stark_params::points::{meets_targets, A, ATTEST, A_PRIME, B, NAMED};
use stark_params::rounds_line_bits as line;
use stark_params::{Report, Round};

fn close(x: f64, y: f64) -> bool {
    (x - y).abs() < 0.05
}

#[test]
fn one_bare_line_is_61_9_bits() {
    assert!(close(line(&A), 61.9), "{}", line(&A));
}

#[test]
fn point_a_is_80_8_on_queries_and_80_1_provable() {
    let r = Report::of(&A);
    assert!(close(r.query, 80.8), "{}", r.query);
    assert!(close(r.fold, 80.1), "{}", r.fold);
    assert!(close(r.deep, 80.9), "{}", r.deep);
    assert!(close(r.provable, 80.1));
    assert_eq!(r.weakest, Round::Fold);
    assert!(r.out_of_domain > 110.0 && r.composition > 119.0);
}

#[test]
fn capacity_matches_the_parameter_table() {
    for (p, c) in [(A, 142.0), (A_PRIME, 139.0), (B, 135.0), (ATTEST, 184.0)] {
        assert!(close(Report::of(&p).capacity, c), "{:?}", Report::of(&p));
    }
}

/// The capacity heuristic column is the query capacity alone. Even at
/// capacity a fold over F_p² errs with about N/|F|, so with its 21-bit grind
/// no deployed point's heuristic is above 126 bits. The heuristic's conjecture
/// is disproved (ePrint 2025/2046, 2026/782); not a security level.
#[test]
fn the_challenge_field_caps_every_deployed_point_at_126() {
    for (_, p) in NAMED {
        assert!(close(Report::of(&p).conjectured, 126.0));
    }
}

#[test]
fn attestation_query_phase_is_about_100_and_provable_80() {
    let r = Report::of(&ATTEST);
    assert!(r.query > 99.0 && r.query < 101.0, "{}", r.query);
    assert!(close(r.provable, 80.1));
}

#[test]
fn no_deployed_point_meets_the_binding_floors() {
    for (name, p) in NAMED {
        assert!(!meets_targets(&p), "{name}");
    }
}
