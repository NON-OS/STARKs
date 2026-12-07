# air8/src/shield4

The v4 transfer ([docs/30](../../../docs/30-transfer-v4.md)): v3's columns, transitions,
expressions and rule helpers (`shield`), with owner tags, the asset in three limbs, the queue's
8-leaf subtree and each input's position bound; 80 public words.

| file | role |
|---|---|
| `air.rs`, `layout.rs`, `mod.rs` | the AIR, the block schedule and public words, the rules gathered |
| `spend.rs`, `nullify.rs`, `insert.rs`, `values.rs` | the rules: spends, nullifiers and outputs, the subtree and insert, values and bounds |
| `hash.rs`, `witness.rs`, `trace.rs`, `fill.rs` | the hashes, the witness and the trace it fills |
| `fixture.rs` | the example transfer, and `place` for tests that build their own tree |
