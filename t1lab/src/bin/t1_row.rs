// NONOS Operating System (AGPL-3.0-or-later)
//! One lever setting, measured: prove, encode, decode, verify, and report.
//!
//!     t1_row <log_blowup> <queries> <query_grind> <commit_grind> <deep_grind>
//!            <final_log> <hash: k32|k25> <wire: v1|compact> [attest|transfer|transfer4]
//!
//! Prints one line of `key=value` pairs: proof bytes, zero bytes, prover and
//! verifier seconds, and the summed bits (Johnson radius, BCIKS20) and the
//! capacity heuristic (not a security level) of the set.

use stark8::air::Air;
use stark8::hash::{Hash, Keccak, Keccak25};
use stark8::stark::{prove_with, verify_with, Params};
use stark8::wire::{decode_compact, encode, encode_compact};
use std::time::Instant;
use t1lab::fixture::{attestation, transfer, transfer4};

fn run<H: Hash, A: Air>(
    air: &A,
    t: &[Vec<stark8::Fp>],
    p: &Params,
    compact: bool,
) -> (Vec<u8>, f64, f64) {
    let t0 = Instant::now();
    let proof = prove_with::<H, _>(air, t, p, b"t1 row").expect("proves");
    let prove_s = t0.elapsed().as_secs_f64();
    let bytes = if compact {
        encode_compact::<H, _>(air, p, &proof).expect("binary trees")
    } else {
        encode(&proof)
    };
    let t1 = Instant::now();
    let back = if compact {
        decode_compact::<H, _>(&bytes, air, p).expect("decodes")
    } else {
        proof.clone()
    };
    verify_with::<H, _>(air, &back, p).expect("verifies");
    (bytes, prove_s, t1.elapsed().as_secs_f64())
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    assert!(
        a.len() == 8 || a.len() == 9,
        "see the header for the arguments"
    );
    let circuit = a.get(8).map_or("attest", |c| c.as_str());
    let n = |i: usize| a[i].parse::<u32>().expect("a number");
    let p = Params {
        log_blowup: n(0),
        queries: n(1) as usize,
        query_grind: n(2),
        commit_grind: n(3),
        deep_grind: n(4),
        final_log: n(5),
        log_arity: 1,
    };
    let compact = a[7] == "compact";
    let (bytes, ps, vs, calc) = if circuit == "transfer" {
        let (air, t) = transfer();
        let r = measure(&air, &t, &p, compact, a[6].as_str());
        (r.0, r.1, r.2, t1lab::calc_of(&air, &p))
    } else if circuit == "transfer4" {
        let (air, t) = transfer4();
        let r = measure(&air, &t, &p, compact, a[6].as_str());
        (r.0, r.1, r.2, t1lab::calc_of(&air, &p))
    } else {
        let (air, t) = attestation();
        let r = measure(&air, &t, &p, compact, a[6].as_str());
        (r.0, r.1, r.2, t1lab::calc_of(&air, &p))
    };
    let (_, r) = calc.best_m();
    let zeros = bytes.iter().filter(|&&b| b == 0).count();
    println!(
        "bytes={} zeros={} prove_s={ps:.2} verify_ms={:.1} summed={:.2} capacity_heuristic={:.1}",
        bytes.len(),
        zeros,
        vs * 1e3,
        r.total,
        r.conjectured
    );
}

fn measure<A: Air>(
    air: &A,
    t: &[Vec<stark8::Fp>],
    p: &Params,
    compact: bool,
    h: &str,
) -> (Vec<u8>, f64, f64) {
    match h {
        "k25" => run::<Keccak25, A>(air, t, p, compact),
        _ => run::<Keccak, A>(air, t, p, compact),
    }
}
