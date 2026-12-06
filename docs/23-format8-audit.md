# Format 8: audit scope

What an audit of format 8 covers, what each stated figure rests on, and what is not yet built.
The protocol is in [20-format8.md](20-format8.md), zero knowledge and the wire in
[21-format8-zk-wire.md](21-format8-zk-wire.md), the chain in
[22-format8-on-chain.md](22-format8-on-chain.md).

## 1. In scope

| path | what it is | lines, comments included |
|---|---|---:|
| `stark8/src/fp.rs`, `fp3.rs`, `ntt.rs`, `field.rs` | Goldilocks, F_p³, the transform | 377 |
| `stark8/src/keccak.rs`, `merkle.rs`, `multiproof/` | Keccak-256, trees, multiproofs | 480 |
| `stark8/src/transcript.rs`, `hash/` but Poseidon2 | the Fiat-Shamir chain and the hash interface | 245 |
| `stark8/src/fri/` | radix-8 FRI | 358 |
| `stark8/src/stark/` | domains, caps, composition, masks, salts, DEEP, prover, verifier, replay | 1,198 |
| `stark8/src/wire/` | the version 1 and version 2 encodings | 388 |
| `air8/src/attest/`, `air8/src/poseidon.rs` | the attestation AIR and its Poseidon | 373 |
| `nox_verify/src/format8.rs` | the gate's entry point | 46 |
| `spec/format8/params.txt`, `spec/attest8/` | the parameter set, pinned proofs, constants, known answers | |

`stark8` is `no_std` with no dependencies; `air8` depends on `stark8` alone.

## 2. Out of scope

- Format 7 (`nonos-stark`, `stark_proofs`, the format 7 reader in `nox_verify`): a separate system
  at 78 summed bits, being retired.
- `evm/`: a measurement instrument, not the on-chain deliverable.
- `stark8/src/poseidon2/`, `hash/poseidon2.rs` and `air8/src/p2/`: built and tested against
  Plonky3, but no pinned statement uses them yet.
- The wire's version 2: decoded into version 1's proof and checked by the same verifier, but not
  yet a pinned format.

## 3. Every figure and what holds it

| figure | held by |
|---|---|
| 100.39 summed bits (Johnson radius, BCIKS20) at the caps | `stark_params/tests/format8.rs`, every admitted instance; a Lean statement re-run on each parameter change |
| the parameter set and caps the verifier uses | `stark8/tests/format8.rs`, `stark_params/tests/format8.rs`, key by key against `params.txt` |
| an AIR beyond the caps is refused by both sides | `stark8/tests/stark.rs`, `an_air_beyond_the_caps_is_refused` |
| tampered proofs and false statements are refused | `stark8/tests/stark.rs`, `false_statements_and_tampering_are_refused`; `air8/tests/wire.rs`, a flip at 97 offsets |
| two proofs of one statement share no digest | `stark8/tests/stark.rs`, `two_proofs_of_one_statement_share_no_digest` |
| the chunk masks cancel and stay below degree n | `stark8/tests/zk.rs`, `masked_chunks_sum_to_h_and_fit_below_n` |
| one encoding per proof, 112,677 bytes | `air8/tests/wire.rs`; fuzz targets `decode8`, `decode8c`, `mutate8` |
| the verifier as specified | `ref/`, run against the gate on 128 cases (`ref/differential.py`) |
| every challenge drawn | `spec/attest8/*/kat.txt`, held by `air8/tests/kat.rs` and `ref/kat.py` |
| the Poseidon constants are format 7's | `air8/tests/attest.rs`, `the_pinned_poseidon_constants_are_the_engines` |
| 2.0 s and 13 MB to prove an attestation on one core (Xeon at 2.3 GHz) | `air8/src/bin/bench_attest8.rs`, `ci/bench.py` |
| reproducible binaries, clean build under two minutes | `ci/reproduce8.py` |

## 4. Assumptions

Check first: **assumption D (DEEP with one extra challenge, [27-deep-delta.md](27-deep-delta.md)).**
BCIKS20's correlated agreement for lines and affine spaces (their Theorem 1.6) is a count
statement: it holds when the challenges are drawn from a subset of the code's field, here
F_p^3 inside K' = F_p^3[Y]/(Y^2 - r), the field over which the 2-interleaved code is Reed-Solomon.
The DEEP batch with gamma_i and delta gamma_i rests on it; nothing else in format 8 does.

- Keccak-256 behaves as a random oracle for Fiat-Shamir, the leaf salts and the grinds.
- The proximity-gaps bound of BCIKS20 up to the Johnson radius, with m = 64. The capacity heuristic
  printed beside it assumes a conjecture that is disproved (ePrint 2025/2046, 2026/782) and is not
  a security level.
- Grinds are charged at their bits: a prover with 2^g more work than the honest one gains g bits on
  the round a grind precedes, and no more. Every format 8 grind is one nonce, so a fresh draw after
  it costs 2^g; a grind chained in 2^c pieces is credited at g - c (NKA-2026-016,
  `Shield.T1.Grind.credit`).

## 5. Not yet built

- One transfer in one transaction under 600k gas: the T1 verifier ([25-t1-verifier.md](25-t1-verifier.md))
  measures 3.11M (Yul) and 4.31M (Vyper) in total at 101.708 bits, calldata alone 0.95M.
- Prover figures on a low-end laptop core and an ARM board.
- A machine-checked statement of the zero-knowledge simulator.

## 6. Where to start

`stark8/src/stark/verify.rs` in transcript order, beside `ref/stark.py`, which states the same
checks in about a hundred lines; then `fri/verify.rs`, `merkle.rs`, `wire/decode.rs`; then the
soundness calculator's rounds (`stark_params/src/rounds.rs`) against section 4 of
[20-format8.md](20-format8.md).
