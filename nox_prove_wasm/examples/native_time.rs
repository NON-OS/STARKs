// NONOS Operating System (AGPL-3.0-or-later)

//! The two proofs of `js/phone.mjs`, native, for reference: the pinned T1
//! statement and the user transfer of spec/t1-user, `runs` times each, each
//! proof checked against its pinned bytes; min, median and max wall time.
//! Threads follow `NONOS_PROVER_THREADS` with the `threads` feature.
//!
//!     cargo run --release -p nox_prove_wasm --example native_time -- [runs]

use nox_prove_wasm::{prove_example, witness::prove_npw};
use std::time::Instant;

const DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../spec");

fn time(name: &str, runs: usize, want: &[u8], prove: impl Fn() -> Vec<u8>) {
    let mut t: Vec<f64> = (0..runs)
        .map(|_| {
            let s = Instant::now();
            let p = prove();
            let e = s.elapsed().as_secs_f64();
            assert!(p == want, "{name}: the proof differs from the pinned bytes");
            e
        })
        .collect();
    t.sort_by(f64::total_cmp);
    let (lo, mid, hi) = (t[0], t[t.len() / 2], t[t.len() - 1]);
    println!("{name}: min {lo:.3} s, median {mid:.3} s, max {hi:.3} s");
}

fn main() {
    let runs = std::env::args()
        .nth(1)
        .map_or(5, |a| a.parse().expect("runs"));
    let read = |p: &str| std::fs::read(format!("{DIR}/{p}")).expect("spec file");
    let (t1, user, npw) = (
        read("t1/proof.bin"),
        read("t1-user/proof.bin"),
        read("t1-user/witness.npw"),
    );
    time("t1", runs, &t1, || prove_example().expect("proves"));
    time("user", runs, &user, || {
        prove_npw(&npw, b"t1 user golden vector").expect("proves")
    });
}
