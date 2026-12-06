// NONOS Operating System (AGPL-3.0-or-later)
//! One attestation proof at the attestation point, for the benchmark table:
//! a fixture 256-slot tree, the kernel kind at slot 3, fixed entropy. Prints
//! the proof's size and the prover's wall time; `ci/bench.py` adds threads,
//! memory limits and peak resident memory around it.
//!
//!     bench_attest

use stark_proofs::attest::{leaf, prove, Statement, Witness, DEPTH, KIND_KERNEL, KIND_PAD, POINTS};
use stark_proofs::crypto::stark::air::{Poseidon, RATE};
use stark_proofs::crypto::stark::field::Fp;
use stark_proofs::crypto::stark::hash::keccak256;
use stark_proofs::host::die;

const SLOT: usize = 3;

fn main() {
    let h = Poseidon::new(stark_proofs::attest::LOG_ROUNDS, [Fp::ZERO; RATE]);
    let digest = keccak256(b"fixture kernel");
    let mut level: Vec<[Fp; RATE]> = (0..1usize << DEPTH)
        .map(|i| match i {
            SLOT => leaf(KIND_KERNEL, &digest),
            _ => leaf(KIND_PAD, &keccak256(format!("fixture pad {i}").as_bytes())),
        })
        .collect();
    let (mut siblings, mut right, mut i) = (Vec::new(), Vec::new(), SLOT);
    while level.len() > 1 {
        siblings.push(level[i ^ 1]);
        right.push(i & 1 == 1);
        i >>= 1;
        level = level.chunks(2).map(|p| h.compress(&p[0], &p[1])).collect();
    }
    let st = Statement::new(level[0], digest, KIND_KERNEL).unwrap_or_else(|| die("a provable kind"));
    let entropy: Vec<u8> = (0..512).map(|i| ((7 * i + 3) % 256) as u8).collect();
    let t = std::time::Instant::now();
    let proof = prove(&st, &Witness { siblings, right }, &entropy, POINTS[0])
        .unwrap_or_else(|e| die(&format!("{e:?}")));
    println!("proved {} bytes in {:.2} s", proof.len(), t.elapsed().as_secs_f64());
}
