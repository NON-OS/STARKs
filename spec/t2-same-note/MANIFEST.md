# One note spent twice, at the T2 set

A statement every verifier must refuse: one ETH note of 500 spent as both inputs, so the two nullifiers are equal (words 24 to 27 and 28 to 31), and three outputs of 400, 300 and 285 with a fee of 10 and a tip of 5. The constraints hold for it, so the proof is valid: `stark8` verifies it against the AIR built without the word check. `TransferAir::new`, `ref/transfer_air.py`, and the Yul and Vyper verifiers generated here refuse it by its words. The T2 verifier deployed on mainnet from `875988c` predates that check and accepts it; the pool refuses it (`contracts/src/transfer.vy`, "spent"). Written by `emit_t2_same_note` of `t1lab`, feature `forge`, from the entropy `t2 same note`.

| bytes | keccak256 |
|---|---|
| 70536 | `03d1258b920c32b69230d0b7a2c06c0327a0e9474bd4589df62c50717f300ee0` |
