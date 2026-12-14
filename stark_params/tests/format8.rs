// NONOS Operating System (AGPL-3.0-or-later)
//! Format 8 clears 100 bits on the summed error (Johnson radius, BCIKS20) and
//! the capacity heuristic's margin of 128 (not a security level: its
//! conjecture is disproved, ePrint 2025/2046, 2026/782) at every admitted
//! instance, and the calculator's set is the constants file's.

use stark_params::points::{FORMAT8, GOLDILOCKS};
use stark_params::{Params, Report};

pub fn constants() -> Vec<(String, u64)> {
    include_str!("../../spec/format8/params.txt")
        .lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .map(|l| {
            let (k, v) = l.split_once('=').expect("key = value");
            (k.trim().to_string(), v.trim().parse().expect("a number"))
        })
        .collect()
}

fn get(k: &str) -> u64 {
    constants()
        .into_iter()
        .find(|c| c.0 == k)
        .unwrap_or_else(|| panic!("{k}"))
        .1
}

#[test]
fn the_calculator_holds_the_constants_file() {
    let f = &FORMAT8;
    assert_eq!(get("modulus"), GOLDILOCKS);
    assert_eq!(get("modulus"), f.modulus);
    let pairs = [
        ("ext_degree", f.ext_degree as u64),
        ("log_blowup", f.rate_bits as u64),
        ("fold_log", f.fold_log as u64),
        ("queries", f.queries as u64),
        ("query_grind", f.query_grind as u64),
        ("commit_grind", f.commit_grind as u64),
        ("deep_grind", f.deep_grind as u64),
        ("final_log", f.final_log as u64),
        ("johnson_m", f.m as u64),
        ("max_log_domain", f.log_domain as u64),
        ("max_log_rows", f.log_trace as u64),
        ("max_degree", f.max_degree as u64),
        ("max_constraints", f.constraints as u64),
    ];
    for (k, v) in pairs {
        assert_eq!(get(k), v, "{k}");
    }
    // modulus and the non-residue of the cubic, the Merkle arity, the row-set
    // rows and the pairing of the DEEP coefficients belong to the engine alone
    // (stark8/tests/format8.rs): the rows bound the work of the verifier, and the
    // two DEEP lines charged here cover the paired batch. Everything else is here.
    assert_eq!(constants().len(), pairs.len() + 5, "every key is checked");
}

#[test]
fn every_admitted_instance_clears_100_summed_and_128_conjectured() {
    // The domain is always n · 2^b; the composition's degree and count are
    // at their caps, the weakest case of each.
    for log_trace in 1..=FORMAT8.log_trace {
        let p = Params {
            log_trace,
            log_domain: log_trace + FORMAT8.rate_bits,
            ..FORMAT8
        };
        let r = Report::of(&p);
        assert!(
            r.total >= 100.0 && r.conjectured >= 128.0,
            "n = 2^{log_trace}: {r:?}"
        );
    }
    let r = Report::of(&FORMAT8);
    assert_eq!(r.folds, 6);
    assert!(r.total > 100.3 && r.total < 100.5, "{}", r.total);
}

#[test]
fn the_sum_is_never_above_the_weakest_round() {
    for (_, p) in stark_params::points::NAMED
        .iter()
        .chain([("8", FORMAT8)].iter())
    {
        let r = Report::of(p);
        assert!(r.total <= r.provable + 1e-9);
    }
}

#[test]
fn the_on_chain_measurement_set_clears_the_floors() {
    let r = Report::of(&stark_params::points::EVM8_ATTEST);
    assert!(r.total >= 100.0 && r.conjectured >= 128.0, "{r:?}");
    assert_eq!(r.folds, 2);
}
