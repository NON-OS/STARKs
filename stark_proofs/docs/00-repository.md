# Repository

What each directory holds.


| path | what it is |
|---|---|
| `nonos-stark/` | the engine: Goldilocks and F_p², NTT and LDE, DEEP-FRI, Merkle over Keccak and Poseidon, the AIR traits, provers and verifiers |
| `stark_proofs/` | the circuits: notes, keys, join-split, nullifiers, attestation, activity; their audits, tamper tests and emitters in `src/bin`. Without its default `std` feature the prove path builds as `no_std` + `alloc`, for an operating system to prove in |
| `nox_prover/` | what a wallet links: the prover behind a C, wasm and Rust interface, with progress and cancellation |
| `nox_verify/` | the `no_std` verifier that reads a statement's program image; what a gate links |
| `nox_verify_wasm/` | the same verifier as a browser module, with its JavaScript interface |
| `note_seal/` | sealing a note's opening to its payee (X-Wing) |
| `ocean/` | the reference client in Zig: keys, notes, the tree mirror, sealed notes, the 36 and 37 word intents, the activity tag and key commitment; pinned to the same vectors |
| `lean/` | the machine-checked core |
| `spec/` | each statement's program, pinned proofs and manifest, and the wallet vectors |
| `stark_proofs/docs/` | format 7's reference: the field, Poseidon, keys and notes, trees, soundness, zero knowledge, the transcript, verification |
| `stark8/` | the format 8 engine: Goldilocks with cubic-extension challenges, a split and masked composition, FRI at radix 8, the wire encoding; `no_std`, no dependencies |
| `air8/` | the format 8 circuits: the attestation statement, the same words as format 7's |
| `stark_params/` | the soundness calculator: every round's bits, their sum (Johnson radius, BCIKS20) and the capacity heuristic, held to `spec/format8/params.txt` |
| `fuzz/` | fuzzing the verifiers' parsers and checks, format 7 and format 8, with seed corpora |
| `ref/` | a second format 8 verifier in Python, standard library only, run differentially against the gate in CI |
| `evm/` | a format 8 verifier in Solidity and Yul, the instrument the on-chain gas is measured with |

Read next: [03-keys-notes-nullifiers.md](03-keys-notes-nullifiers.md) for keys, notes
and nullifiers, [12-soundness.md](12-soundness.md) for the soundness argument,
[verify.md](verify.md) for verifying a proof, [PARAMS.md](PARAMS.md) for every constant,
and [THREAT.md](THREAT.md) for what is defended.
