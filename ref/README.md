# Reference verifier

A format 8 verifier in Python, standard library only, written from the
protocol rather than ported line by line from the Rust. It exists to be read
and to disagree: CI runs it against the gate's Rust check on the pinned
attestation and transfer proofs and on mutants of them, and any difference in acceptance
or refusal class fails the build.

| file | content | Rust counterpart |
|---|---|---|
| `keccak.py` | Keccak-256, original padding | `stark8/src/keccak.rs` |
| `field.py` | Goldilocks and F_p[X]/(X^3 - 2) | `stark8/src/fp.rs`, `fp3.rs` |
| `transcript.py` | the Keccak chain, draws, grinds | `stark8/src/transcript.rs` |
| `wire.py` | the version 1 decoder | `stark8/src/wire` |
| `merkle.py` | salted leaves, paths at any arity | `stark8/src/merkle.rs` |
| `fri.py` | radix-8 FRI | `stark8/src/fri` |
| `shape.py` | domains, caps, row constraints, the transcript's opening | `stark8/src/stark/domain.rs`, `caps.rs`, `rowsets.rs` |
| `stark.py` | the verifier | `stark8/src/stark/verify.rs` |
| `attest.py` | the attestation AIR | `air8/src/attest` |
| `verify8.py` | one proof from the command line | `nox_verify::format8` |
| `differential.py` | the differential test | `nox_verify/src/bin/verify8_cases.rs` |
| `poseidon2.py` | Poseidon2 width 8, the pool tree's node and EMPTY_ROOT | `stark8/src/poseidon2` |
| `shield.py` | the note scheme's tagged hashes: nk, pk, the owner tag, cm, nf | `air8/src/shield/hash.rs` |
| `transfer_layout.py` | the transfer AIR's columns, schedule and rule expressions | `air8/src/shield/layout.rs`, `expr.rs` |
| `transfer_rules.py` | its row rules, in the engine's order | `air8/src/shield/program.rs`, `spend.rs`, `nullify.rs` |
| `transfer_inst.py` | its rules for given words, gathered on stand-ins | `air8::shield::instantiate` |
| `transfer_air.py` | the transfer AIR's constraints | `air8/src/shield/air.rs` |
| `transfer8.py` | the pinned transfer proof and its known answers | `nox_verify::format8::verify_transfer` |
| `kat.py` | every challenge drawn, against `kat.txt` | `air8/src/bin/emit_kat8.rs` |

The attestation AIR's Poseidon constants are read from
`spec/attest8/poseidon.txt`, which a Rust test pins to the engine's.

    python3 ref/verify8.py spec/attest8/kernel/proof.bin spec/attest8/kernel/publics.json
    cargo build --release -p nox_verify --bin verify8_cases
    python3 ref/differential.py target/release/verify8_cases 96
    python3 ref/kat.py

A pinned proof verifies in about a second.
