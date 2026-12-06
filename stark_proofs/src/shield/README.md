# stark_proofs/src/shield

Format 7's shielded-pool circuits on `nonos-stark`: the join-split transfer and its bindings
(`join/`), notes and their limbs (`note/`), the key hierarchy (`key/`), pool membership
(`member/`), the nullifier set as an indexed Merkle tree (`imt/`), batch settlement (`batch/`),
aggregation of transfers (`agg/`), the live gate (`live/`), permutation and wide-arithmetic
helpers (`perm/`, `wide/`), and the witness wire (`wire*.rs`, `witness_wire.rs`). Each subdirectory
holds its tests beside it (`test/`, `*_test.rs`).

Format 8's transfer is `air8/src/shield`; this tree is kept for format 7's consumers.
