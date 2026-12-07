# t1lab

Measurements toward one transfer in one transaction under the format 8 engine. Nothing here is a
pinned format except the T1 set's pinned proof.

| binary | what it does |
|---|---|
| `emit_t1_transfer` | writes `spec/t1`: the T1 transfer proof, its words, known answers, shape and manifest |
| `t1_row` | proves, encodes, verifies one lever setting and prints bytes, time and summed bits |
| `t1_plan`, `whir_row` | the parameter search and the WHIR comparison of docs/24 |
| `sweep.py` | the proof-bytes sweep of docs/29: every rate, grind, final degree and digest width at 100 bits |

T1 is rate 2^-6, 26 queries, grinds 24/20/20, final degree 2^6, 25-byte Keccak digests and the
compact wire: 101.708 summed bits, proved in `lean/Shield/T1.lean`.

    cargo build --release -p t1lab --bin emit_t1_transfer
    NONOS_PROVER_THREADS=4 target/release/emit_t1_transfer t1 && diff -r spec/t1 t1
