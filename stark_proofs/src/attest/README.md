# stark_proofs/src/attest

Format 7's attestation statement: one slot of a 256-slot policy or boot tree, under root R, the
leaf of context digest D with kind K. `circuit.rs` lays out the AIR, `native.rs` computes the leaf
and tree natively, `prove.rs` proves, `test.rs` checks honest and forged slots. Format 8's
attestation is `air8/src/attest`.
