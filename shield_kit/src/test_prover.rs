// NONOS Operating System (AGPL-3.0-or-later)

//! A stand-in for the prover of op 4, for fuzzing the device API at the
//! speed of its other ops: everything op 4 does but the STARK (the parse,
//! the checks, the words, the trace fill and its wipe, the response) runs
//! as in a release, and the body is `TEST_PROOF` and a digest of the
//! words, which no verifier accepts. It exists only with the feature
//! `test_prover` and only with debug assertions on (as `cargo fuzz` builds
//! by default); a release build with the feature does not compile.

#[cfg(not(debug_assertions))]
compile_error!("the test prover of shield_kit is for fuzzing only: build it with debug assertions");

use alloc::vec::Vec;
use stark8::keccak::keccak256;

/// What a test proof starts with.
pub const TEST_PROOF: &[u8; 16] = b"NSK1 TEST PROOF.";

/// The stand-in proof of a transfer with public `words`.
pub fn prove(words: &[u64]) -> Vec<u8> {
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    [&TEST_PROOF[..], &keccak256(&bytes)].concat()
}
