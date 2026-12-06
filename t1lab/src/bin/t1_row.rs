// NONOS Operating System (AGPL-3.0-or-later)
//! One lever setting, measured: prove, encode, decode, verify, and report.
//!
//!     t1_row <log_blowup> <queries> <query_grind> <commit_grind> <deep_grind>
//!            <final_log> <hash: k32|k25> <wire: v1|compact>
//!
//! Prints one line of `key=value` pairs: proof bytes, zero bytes, prover and
//! verifier seconds, and the summed and conjectured bits of the set.

use stark8::hash::{Hash, Keccak, Keccak25};
use stark8::stark::{prove_with, verify_with, Params};
use stark8::wire::{decode_compact, encode, encode_compact};
use std::time::Instant;
use t1lab::fixture::attestation;

fn run<H: Hash>(p: &Params, compact: bool) -> (Vec<u8>, f64, f64) {
    let (air, t) = attestation();
    let t0 = Instant::now();
    let proof = prove_with::<H, _>(&air, &t, p, b"t1 row").expect("proves");
    let prove_s = t0.elapsed().as_secs_f64();
    let bytes = if compact {
        encode_compact::<H, _>(&air, p, &proof).expect("binary trees")
    } else {
        encode(&proof)
    };
    let t1 = Instant::now();
    let back = if compact {
        decode_compact::<H, _>(&bytes, &air, p).expect("decodes")
    } else {
        proof.clone()
    };
    verify_with::<H, _>(&air, &back, p).expect("verifies");
    (bytes, prove_s, t1.elapsed().as_secs_f64())
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    assert_eq!(a.len(), 8, "see the header for the arguments");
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
    let (bytes, ps, vs) = match a[6].as_str() {
        "k25" => run::<Keccak25>(&p, compact),
        _ => run::<Keccak>(&p, compact),
    };
    let (air, _) = attestation();
    let calc = stark_params::Params {
        modulus: stark8::fp::P,
        ext_degree: 3,
        log_domain: air8::attest::LOG_ROWS + p.log_blowup,
        rate_bits: p.log_blowup,
        fold_log: stark8::fri::FOLD_LOG,
        queries: p.queries as u32,
        query_grind: p.query_grind,
        commit_grind: p.commit_grind,
        deep_grind: p.deep_grind,
        log_trace: air8::attest::LOG_ROWS,
        max_degree: 9,
        constraints: (stark8::air::Air::constraints(&air)
            + stark8::air::Air::boundaries(&air).len()) as u32,
        final_log: p.final_log,
        m: 64,
    };
    let (_, r) = calc.best_m();
    let zeros = bytes.iter().filter(|&&b| b == 0).count();
    println!(
        "bytes={} zeros={} prove_s={ps:.2} verify_ms={:.1} summed={:.2} conjectured={:.1}",
        bytes.len(),
        zeros,
        vs * 1e3,
        r.total,
        r.conjectured
    );
}
