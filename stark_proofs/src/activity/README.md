# stark_proofs/src/activity

Format 7's activity statement: in week e, the holder of one nullifier key spent k different notes
whose nullifiers are leaves of the week's spend root; the week's tag is T and the reward goes to
the owner digest P. `circuit.rs` lays out the AIR, `native.rs` computes it natively, `prove.rs`
proves, `test.rs` checks honest claims and every refusal.
