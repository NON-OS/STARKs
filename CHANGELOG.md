# Changelog

Format 8 and its verifiers. Git holds the detail.

## 2026-12-07

- T1 set: 27 queries after a 20-bit query grind, every grind 20 bits, 100.69 summed bits
  (`Shield.T1.t1_summed_bits`). The prover's 99th percentile over 100 statements is 6.99 s on
  one thread and 1.96 s on four. `spec/t1` re-pinned (61,282 bytes, `878a3761…fe71`); the Yul
  call is 2,637,303 gas.
- The transfer statement queues public payments: a payer computes a note's commitment from the
  recipient's four-lane owner tag, and each transfer inserts up to four queued notes with its three
  outputs as one 8-leaf subtree. 80 public words; the asset in three limbs; each input's position
  bounded below its own outputs. `spec/transfer8` and `spec/shield` re-emitted, every verifier
  regenerated. The previous statement is `air8::shield_v3`, a test fixture only.
- `evm/vyper/t1_entry.vy`: a Vyper `verify` in front of the Yul verifier, admitting only the
  pinned code of the verifier and its parts.
- `evm/src/Poseidon2.sol`: Poseidon2 in Yul, 16,156 gas a permutation.
- `t1lab`'s `t1_grind_times`: the prover's time across statements.
- Every count the verifiers' generators depend on is read from `spec/t1/shape.txt`.

## 2026-12-06

- DEEP with one extra challenge δ: one row sum a query; the DEEP round charged as two lines.
- The T1 verifier on chain, in Vyper and in Yul, on the compact wire with 25-byte digests and
  final degree 2^6.
- The prover on every core, its bytes independent of the thread count.
