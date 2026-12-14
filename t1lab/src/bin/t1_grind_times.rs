// NONOS Operating System (AGPL-3.0-or-later)
//! The prover's time across statements at the pinned set: the grinds make it
//! each statement's luck, so one proof's time says little.
//!
//!     t1_grind_times <shape.txt> <proofs>
//!
//! Proves the example transfer under `proofs` entropies (`t1 grind 0`, ...),
//! on the threads `NONOS_PROVER_THREADS` allows, and prints one line a proof
//! (its seconds and its least query nonce) and then the 50th, 90th and 99th
//! percentiles and the mean.

use stark8::hash::Keccak25;
use stark8::stark::{prove_with, Params};
use std::time::Instant;
use t1lab::fixture::transfer;

fn shape(path: &str) -> Params {
    let text = std::fs::read_to_string(path).expect("shape.txt");
    let get = |k: &str| -> u32 {
        text.lines()
            .find_map(|l| l.strip_prefix(k)?.strip_prefix(' ')?.parse().ok())
            .unwrap_or_else(|| panic!("{k} in shape.txt"))
    };
    Params {
        log_blowup: get("log_blowup"),
        queries: get("queries") as usize,
        query_grind: get("query_grind"),
        commit_grind: get("commit_grind"),
        deep_grind: get("deep_grind"),
        final_log: get("final_log"),
        log_arity: get("log_arity"),
        zk_margin: get("zk_margin"),
        pair_gammas: get("pair_gammas") == 1,
    }
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    assert_eq!(a.len(), 2, "see the header for the arguments");
    let p = shape(&a[0]);
    let n: usize = a[1].parse().expect("a count");
    let (air, t) = transfer();
    let mut secs = Vec::with_capacity(n);
    for i in 0..n {
        let entropy = format!("t1 grind {i}");
        let t0 = Instant::now();
        let proof = prove_with::<Keccak25, _>(&air, &t, &p, entropy.as_bytes()).expect("proves");
        let s = t0.elapsed().as_secs_f64();
        println!("proof={i} s={s:.2} query_nonce={}", proof.fri.query_nonce);
        secs.push(s);
    }
    secs.sort_by(f64::total_cmp);
    // The nearest-rank percentile: the least time at or above that share.
    let at = |q: usize| secs[(q * n).div_ceil(100).max(1) - 1];
    let mean = secs.iter().sum::<f64>() / n as f64;
    println!(
        "proofs={n} p50={:.2} p90={:.2} p99={:.2} mean={mean:.2} max={:.2}",
        at(50),
        at(90),
        at(99),
        secs[n - 1]
    );
}
