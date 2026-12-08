// NONOS Operating System (AGPL-3.0-or-later)

//! The prover of this crate, built natively, writes the pinned proof byte for
//! byte; js/bench.mjs checks the wasm builds against the same file.

#[test]
fn the_example_proof_is_the_pinned_proof() {
    let want = include_bytes!("../../spec/t1/proof.bin");
    let got = nox_prove_wasm::prove_example().expect("proves");
    assert_eq!(got.len(), want.len());
    assert!(got == want, "the proof bytes differ from spec/t1/proof.bin");
}
