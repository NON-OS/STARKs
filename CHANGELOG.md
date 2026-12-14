# Changelog

Format 8 and its verifiers. Git holds the detail.

## 2026-12-14

- The generated verifiers refuse a statement whose two nullifiers are equal, one note spent as
  both inputs: the T1 and T2 Yul replays (`ci/gen_yul_replay.py`), the T1 Vyper replay
  (`evm/vyper/t1_replay.vy`) and the reference (`ref/transfer_air.py`), as `TransferAir::new`
  already did. Before, only the native constructor refused it: the AIR does not constrain it, so
  the Yul, Vyper and Python verifiers accepted a valid proof of it. The entries are regenerated
  with the new code hashes. The T2 verifier on mainnet, generated at `875988c`, predates the
  check; the pool refuses such a statement (`transfer.vy`, `"spent"`) and cannot be changed.
- `spec/t2-same-note`: a valid T2 proof of one ETH note of 500 spent twice, emitted by
  `emit_t2_same_note` (feature `forge` of `air8` and `t1lab`, never in a default build), byte for
  byte from fixed entropy. `stark8` verifies it against the AIR without the word check; the Yul
  verifier refuses it (`evm/tests/test_t1_yul_verifier.py`), and passed it before this change.
- Lean: the out-of-domain degree of T2 is the degree of the identity, 16,438
  (`8 (2^11 - 1) + 61 + 1`), derived in `the_constants_are_the_set`; it was charged as 16,384. No
  figure moves. `Shield.T2.t2_with_the_hash` proves the rounds and the 280-bit hash together, at
  `2^-140` per unit of work, between 139.5 and 139.6 bits; the text said about 140.2, which was
  wrong.
- Corrections: the pinned T2 proof has 564,288 bits, all flipped and refused (560,928 was the
  count of an earlier, shorter proof); T2 DEEP draws 111 coefficients, not 110; `stark_params`
  fixes `m = 5` and prints 141.45 (the text said `m = 6`, 141.19); the README names the live
  deployment.
- `docs/11-review.md`: an adversarial review of this repository, the pool and the wallet, 23
  findings, each with its status and the test that holds it.

- Format 8, T1 and the on-chain measurement set draw a second DEEP coefficient for each column at
  gz, as T2 does (`Params::pair_gammas` in every named set, `pair_gammas = 1` in
  `spec/format8/params.txt`): the batch is one affine space and BCIKS20 Theorem 1.6 applies as
  stated. Assumption D is no longer used by any set; docs/03 section 3.4 keeps it as history. No
  figure moved: DEEP keeps its charge of two lines, as ε + 1/|K| ≤ 2ε.
- Lean decides format 8 at every admitted trace length, above 100 summed bits and between 2^-100.4
  and 2^-100.3 at its caps, and the measurement set below 2^-105 (`lean/Shield/Format8.lean`, no
  axioms); `Shield.T1.affine_term_within_a_line`; `t1lab/tests/lean_set.rs` holds `FORMAT8` to it.
- Emitted again, each set identity now naming its margin and the pairing: `spec/t1` 51,826 bytes,
  `16f0ab0f…08da`; `spec/t1-user` 52,501 bytes; `spec/transfer8` `95fb5b4d…ca8d`; `spec/attest8`;
  `spec/evm8`; `spec/nsk1`. The T1 Yul and Vyper verifiers and the format 8 Solidity verifier are
  regenerated or redrawn; `spec/t2` and the T2 Yul are unchanged. `t2_consts.vy` gives the 111
  coefficients T2 draws. On a local anvil the T1 pin passes at 2,387,945 gas and the user transfer
  at 2,406,173; 1,000 forged each, 0 accepted.
- `emit_evm8` writes the 32 bytes of the periodic digest the transcript absorbs.
- T2 DEEP draws a second coefficient for each column at gz (`Params::pair_gammas`), 111
  coefficients in all, so the batch is one affine space and BCIKS20 Theorem 1.6 applies as
  stated; assumption D now bears on T1 and format 8 only. `spec/t2` is emitted again: 70,536
  bytes. On a local anvil the honest proof passes at 3,466,782 gas; 300 forged, 0 accepted.
- The wide Merkle part refuses a leaf salt at or above p, as the native decoder does.
- `TransferAir::new` refuses two equal nullifiers (`air8/tests/same_note.rs`). This is a check of
  the public words, not a constraint of the AIR; the generated verifiers make it from the entry
  above.
- `stark_params` prints the T1 and T2 rows (`tests/transfer_sets.rs`).
- Wording: 141.4 is the sum of the protocol rounds; with the 280-bit hash, 139.5 to 139.6 (see above).

## 2026-12-13

- The T2 set: 140 proven bits. Rate 2^-9, 27 queries, every grind 24 bits, one fold to a last
  layer of degree below 2^8. The summed error lies between 2^-141.5 and 2^-141.4 (Johnson
  radius, BCIKS20, m = 5), decided in Lean with no axioms (`lean/Shield/T2.lean`) and bound to
  `stark8::stark::T2` by `t1lab/tests/lean_set.rs`.
- `stark8`: `Keccak35`, digests and transcript state of 280 bits, two Keccak-256 calls each on
  inputs whose last bytes differ, so a collision costs about 2^140 calls; Keccak-256 alone caps
  a set at 128 (`Shield.T2.the_hash_is_as_wide_as_the_rounds`). The T1 proof is byte for byte
  as before.
- `spec/t2`: the pinned T2 transfer, 70,116 bytes, emitted twice to the same bytes; the reference
  verifier accepts it with every draw equal to `kat.txt` (`NONOS_SET=t2 python3 ref/t1.py`).
- The T2 verifier on chain (`NONOS_SET=t2`, [docs/06-gas.md](docs/06-gas.md) section 6.11): on
  local anvil the honest proof passes at 3,305,132 gas and 300 forged transactions revert, 0
  accepted. The generators now read every claim offset from the shape; the T1 contracts are
  unchanged.
- The gate (`tools/check.sh`) holds T2: every generator at T1 and T2, the T2 pin re-proved and
  compared, the reference and the chain verifier at T2, and every 64th bit of the T2 proof
  flipped and refused. `redteam_t2` flips all 560,928 bits of the pinned proof: 0 accepted.
- The T2 verifier reads no GAS: at T2 the compiler put stack moves between `gas()` and its call,
  which ERC-7562 (OP-012) forbids in ERC-4337 validation, so a bundler would drop every T2
  withdrawal. Its calls ask for `not(0)`, the same gas forwarded under EIP-150;
  `evm/tests/test_gas_opcode.py` holds every verifier contract to the rule at both sets. On
  anvil the honest proof passes at 3,305,132 gas; 300 forged, 0 accepted.
- `zk_rank`: the T2 masks cover the view of a column, rank 60 of 60 at 27 queries.
- The README and the documents name T2 as the set of the pool, state each figure with its
  machine and command, and cite only commits and tests that exist in this history.

## 2026-12-11

- `nox_prove_wasm`: the one-thread module is built with SIMD128, as the threaded one is, so
  keccak-f runs two states to a register. In headless Chromium on 4 x86_64 cores the median T1
  prove drops from about 5.9 s to about 5.0 s, the proof bytes unchanged
  (`nox_prove_wasm/README.md`).

## 2026-12-09

- The zero-knowledge argument for T1 (NKA-2026-168) machine checked in Lean where it is algebra
  (`lean/Shield/LemmaU/SIMULATOR.md`): the trace masks at T1 with every hypothesis discharged,
  p = 2^64 - 2^32 + 1 prime by Pocklington, 2 not a cube modulo p, F_p and F_p[t]/(t^3 - 2)
  fields, the composition masks, and the FRI mask (layer 0 uniform, nothing added at the
  queries). On propext and Quot.sound at most. Checked by Rust test: the count at T1 and z off
  H and L. Assumed: Keccak-256 as a random oracle and uniform prover entropy.
- The Lemma U constants (p, the non-residue, g and its order, the bound, the margin 7, the mask
  columns) bound to the stark8 code by `t1lab/tests/lean_lemma_u.rs`.
- `stark8`: `prove_with_progress`, a hook between the six phases of a proof that can stop it,
  every buffer cleared on that return; the proof bytes are the same with and without it.
  `tests/wipe_scan.rs` scans every block the prover frees for seed and stream words.
- `nox_prove_wasm`: the page prover runs in a dedicated Worker, threaded where the page is
  cross-origin isolated; progress per phase and a cancel that clears its buffers. Under a 4x
  phone emulation the T1 proof takes 24.26 s median at about 204 MiB (`PHONE.md`).
- `ci/verifier_fuzz.py`: mutated T1 and user proofs and replays at other margins through the
  Rust verifier and the chain entry, with the wasm module and the Vyper verifier as further
  judges; seed 20261209, 100,414 cases through the first two, and seed 20261210, 100,414 cases
  through all four: every mutant refused by every judge, both valid proofs accepted by every
  judge, no disagreement. A fixed-seed slice of
  1,018 cases runs in `tools/check.sh`, the local gate the pre-push hook runs.
- `ci/line_ratchet.py`: no Rust source over 125 lines grows and no new one appears.

## 2026-12-08

- **NKA-2026-168 (medium).** The T1 prover masked 2q + 2 trace rows, but over the base field a
  column is seen at 2q + 6 values (q openings, q through the composition, and the out-of-domain
  pair in the cubic extension), so zero knowledge was unproven, short by four values. No linear
  leak of the witness was measured and no exploit is known. T1 now masks 2q + 7 rows, the margin is
  named in the set identity so a proof at another margin is refused, and a rank test pins the full
  view. Soundness is unchanged; every T1 proof and verifier constant was re-made.
- Lemma U machine checked in Lean (`lean/Shield/LemmaU`), the field theory step named on paper.
- **NKA-2026-175 (low).** The browser prover cleared the witness after a proof but left the caller
  entropy in module memory; with the public proof it gives every mask. The entropy is now cleared
  on every path.
- **NKA-2026-176 (low).** The prover cleared its trace buffers but not its zero-knowledge seed,
  salt seed, masks or the hash states that held the seeds, the eight-way salt draws included. They
  are now cleared when dropped. The trace height also counts the mask margin, which it did not.
- `nox_verify_wasm`: every export refuses a range past the module memory instead of trapping.
- Tree depth 26 for the T1 transfer: 2^11 rows, a 2^18 domain, 301 constraints; 100.24 summed bits
  in Lean, which now names the set and holds the Rust set to it (`the_constants_are_the_set`,
  `t1lab/tests/lean_set.rs`). `spec/t1` 52,226 bytes, `4ac01ff9…7b4f`, at 2q + 2 rows; 51,626
  bytes, `3206d969…ce03`, after the NKA-2026-168 re-make.
- NPW1, a user transfer as the prover takes it (`air8/src/shield/input.rs`), checked before proving
  and wiped after; `spec/t1-user` holds a user transfer, its proof and one invalid witness per
  refusal. The four verifiers and the chain red team run on it in CI.
- `nox_prove_wasm`: the T1 prover in a web page, one thread or on Web Workers, with keccak-f in
  wasm SIMD128; the proof bytes equal the native ones. `shield_kit`: the shield device API, no std.
- The entry takes one calldata for one proof. The Yul FRI fold reduces its Horner only where it
  must, and the multiproof walk takes eight steps an iteration: E 1,362,603 to 1,336,033.
- The chain red team never counts the valid proof as a forgery.
- Gas is measured as a transaction pays it, every account cold (EIP-2929): through the entry E
  1,364,599 to 1,402,099. The headline verify figure is the anvil transaction, 2,272,383 gas; the
  calldata floor 2,137,490, not 2,137,370 (at 2q + 2 rows; at 2q + 7, 2,256,628 and 2,114,160).
- The 2,688 gas anvil executes above titanoboa is Osaka: EIP-7883 prices the four MODEXP
  inversions at 1,008 each, not 336 (`evm/modexp_osaka.py`).

## 2026-12-07

- The Yul parts are compiled with the optimizer tuned for call gas (`RUNS` in `evm/tests/evm.py`,
  one million): E 1,457,422, the Yul call 2,378,982 gas. The entry calls the verifier through an
  interface, GAS directly before its STATICCALL (ERC-7562, OP-012).
- T1 moves to rate 2^-7 with 23 queries, every grind 20 bits: 100.24 summed bits, proved in Lean
  with a rational bracket on the square root of 2 (`Shield.T1.t1_summed_bits`). `spec/t1` re-pinned
  (55,594 bytes, `ac974f6b…7d91`); the Yul call is 2,400,899 gas. The verifier generators size
  their twiddle tables and fold offsets from the domain in `spec/t1/shape.txt`.
- The owner tag and the commitment are one truncated permutation each: t = compress(pk, [r0, r1,
  r2, 6]) with a three-lane blinding, cm = compress(t, [v, a0, a1, a2 + 2^48]); lane 7 keeps their
  inputs apart, and the top limb of the asset is refused at 2^48 or above. 75 blocks, 245 row rules
  in 38 sets, 295 constraints. `spec/t1` re-pinned (60,032 bytes, `130698d7…152f`), the Yul call
  2,593,095 gas; `spec/shield` and `spec/transfer8` re-emitted, every verifier regenerated.
  `commit` of `Poseidon2.sol` computes the commitment of a public payment for 15,784 gas.
- The prover: one extension of each matrix shared by every stage; Keccak eight states at a time
  (AVX-512 or AVX2, chosen at run time) for grinds, salts, leaves and nodes; a row-major coset
  transform with AVX-512 butterflies. The proofs of every step are bit-identical. The 99th
  percentile of the T1 transfer over 100 statements is 2.62 s on one thread and 0.99 s on four.
- T1 set: 27 queries after a 20-bit query grind, every grind 20 bits, 100.69 summed bits
  (`Shield.T1.t1_summed_bits`). The 99th percentile of the prover over 100 statements is 6.99 s on
  one thread and 1.96 s on four. `spec/t1` re-pinned (61,282 bytes, `878a3761…fe71`); the Yul
  call is 2,637,303 gas.
- The transfer statement queues public payments: a payer computes the commitment of a note from the
  four-lane owner tag of the recipient, and each transfer inserts up to four queued notes with its
  three outputs as one 8-leaf subtree. 80 public words; the asset in three limbs; the position of
  each input bounded below its own outputs. `spec/transfer8` and `spec/shield` re-emitted, every
  verifier regenerated. The previous statement is `air8::shield_v3`, a test fixture only.
- `evm/vyper/t1_entry.vy`: a Vyper `verify` in front of the Yul verifier, admitting only the
  pinned code of the verifier and its parts.
- `evm/src/Poseidon2.sol`: Poseidon2 in Yul, 16,035 gas a permutation.
- `t1_grind_times` of `t1lab`: the time of the prover across statements.
- Every count the verifiers' generators depend on is read from `spec/t1/shape.txt`.

## 2026-12-06

- DEEP with one extra challenge δ: one row sum a query; the DEEP round charged as two lines.
- The T1 verifier on chain, in Vyper and in Yul, on the compact wire with 25-byte digests and
  final degree 2^6.
- The prover on every core, its bytes independent of the thread count.
