# t1lab

The emitters, red teams and measurements of the transfer sets under the format 8 engine. The
pinned formats here are the proofs of the T1 and T2 sets.

| binary | what it does |
|---|---|
| `emit_t2_transfer` | writes `spec/t2`: the T2 transfer proof, its words, known answers, shape and manifest |
| `redteam_t2` | flips every bit of `spec/t2/proof.bin` alone (or every N-th) and verifies each; exits 1 on any accepted |
| `emit_t1_transfer`, `emit_t1_user` | write `spec/t1` and `spec/t1-user` |
| `redteam` | the T1 red team: `bitflip`, `families` |
| `t1_verify_dir`, `emit_margins` | the verifier over a directory of cases, and proofs at other margins, for the fuzz |
| `t1_grind_times` | prover time over many statements |
| `npw_parse`, `prove_npw`, `emit_nsk1`, `random_user` | the NPW1 witness format and the device API |
| `t1_row` | proves, encodes, verifies one lever setting and prints bytes, time and summed bits |
| `t1_plan`, `whir_row` | the parameter search, and FRI measured beside WHIR on one polynomial of the transfer |
| `sweep.py` | the parameter sweep of docs/03 section 3.5: every rate, grind, final degree and digest width at 100 bits |

T1 is rate 2^-7, 23 queries, grinds 20/20/20, final degree 2^6, 25-byte Keccak digests and the
compact wire: 100.24 summed bits, proved in `lean/Shield/T1.lean`. T2 is rate 2^-9, 27 queries,
grinds 24/24/24, final degree 2^8, 35-byte Keccak35 digests and transcript: 141.4 summed bits,
proved in `lean/Shield/T2.lean`; `tests/lean_set.rs` holds both sets to Lean.

    cargo build --release -p t1lab --bin emit_t1_transfer
    NONOS_PROVER_THREADS=4 target/release/emit_t1_transfer t1 && diff -r spec/t1 t1
    cargo build --release -p t1lab --bin emit_t2_transfer --bin redteam_t2
    NONOS_PROVER_THREADS=4 target/release/emit_t2_transfer t2 && diff -r spec/t2 t2
    target/release/redteam_t2
