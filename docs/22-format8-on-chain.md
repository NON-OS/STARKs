# Format 8 on chain

The protocol is in `20-format8.md`, the wire in `21-format8-zk-wire.md`.

## The measurement instrument

`evm/` holds a format 8 verifier in Solidity with Yul for the query work, compiled with solc 0.8.28
and measured on titanoboa's local EVM under Prague rules; it is a pure static call (Keccak, the
modexp precompile, arithmetic). It accepts the pinned proof in `spec/evm8/attest` and refuses a moved
word, a flipped byte and a cut proof (`evm/tests`). The measurement set is
`stark_params::points::EVM8_ATTEST`: rate 2^-12, 13 queries after a 28-bit grind, four-ary Merkle
trees, 105.5 summed bits. The deliverable verifier is to be written in Vyper 0.4.3; this one measures.

| step | execution gas |
|---|---:|
| the first complete verifier, Solidity throughout | 1,909,529 |
| periodic columns and each query in Yul | 1,315,208 |
| an F_p³ draw from one squeeze | 1,288,028 |
| four-ary trees, rate 2^-12, 13 queries | 1,020,774 |
| modexp powers, a straight-line fold, switch-placed levels | 858,576 |
| split into one file a concern | 866,612 |
| salted leaves, 16 bytes an opening | 872,780 |

Of the last figure about 354k is the attestation circuit at z, whose nine periodic columns and
Poseidon round a final-layer circuit designed for the EVM does not need, and about 39k is each query.

**Row constraints.** Each row set S costs the verifier Z_S(z), |S| multiplications in F_p³, once
for all the constraints on it. The caps bound the rows over every set at 4,096
(`max_row_set_rows`); the transfer AIR uses 43 sets of 307 rows in all.

## One transfer, one transaction

A transaction carrying B bytes of proof and record and spending E in execution costs
max(21000 + 16·B + E, 21000 + 40·B) under the calldata floor of EIP-7623. Proof bytes, measured on
proved, encoded and verified attestation proofs (six entropies each, `stark8::wire`):

| set | queries | version 1 | compact |
|---|---:|---:|---:|
| format 8, rate 2^-3 | 54 | 112,677 | 64,191 |
| rate 2^-8 | 20 | 54,797 | 41,559 |
| rate 2^-10 | 16 | 48,173 | 38,162 |
| rate 2^-12 | 13 | 42,693 | 35,215 |

At 100 provable bits the Johnson bound gives about b/2 bits a query; with the query grind capped at
what a low-end laptop core does in under ten seconds (about 24 bits) and the rate at 2^-12, 13
queries remain, each opening about four trees. With a 1,762-byte record, the floor term alone is
40 · 37.0 kB ≈ 1.48M gas compact, about 1.31M with a Merkle cap and 25-byte digests (not built:
both change the commitment). One transfer in one transaction under 600k total is out of reach at
100 provable bits; what binds is the calldata floor times the query count times the bytes a query
opens.

## Levers, measured

`t1lab/` proves, encodes, decodes and verifies each setting on the attestation circuit (13 columns,
2^9 rows), queries the fewest that give 100 summed bits with grinds of 24 (queries), 20 (each fold)
and 20 (DEEP), and records the prover's time and peak memory (`python3 t1lab/table.py`). On a Xeon
core at 2.3 GHz:

| rate | q | digest | wire | proof B | floor gas | prover s | MB |
|---|---:|---:|---|---:|---:|---:|---:|
| 2^-8 | 20 | 32 | version 1 | 54,797 | 2,278,870 | 9.3 | 23 |
| 2^-8 | 20 | 25 | compact | 36,234 | 1,539,080 | 2.9 | 23 |
| 2^-10 | 16 | 25 | compact | 32,891 | 1,405,600 | 12.1 | 85 |
| 2^-12 | 13 | 25 | compact | 30,265 | 1,300,410 | 33.3 | 333 |

Prover times vary with the grinds' luck (a 24-bit grind averages 6.7 s); rate 2^-12 breaks the
256 MB budget. Floor gas counts the 1,826-byte record as nonzero and binds while E < 24n + 6z.

On the transfer AIR itself (`python3 t1lab/table.py <release dir> - transfer`; 2^12 rows, 53
columns), 25-byte digests on the compact wire:

| rate | q | proof B | floor gas | prover s | MB | bits |
|---|---:|---:|---:|---:|---:|---|
| 2^-6 | 26 | 66,153 | 2,730,740 | 7.7 | 50 | 101.71 summed, Johnson radius, BCIKS20; at final degree 2^6, 101.708, the set before the sweep; T1 is now 25 queries at 100.72 (docs/29) |
| 2^-8 | 20 | 56,818 | 2,359,380 | 38.0 | 173 | 103.77 summed, Johnson radius, BCIKS20 |
| 2^-10 | 16 | 51,309 | 2,139,290 | 58.1 | 667 | 103.75 summed, Johnson radius, BCIKS20 |
| 2^-6, capacity heuristic² | 13 | 36,121 | 1,533,960 | 10.0 | 49 | not a security level |
| 2^-8, capacity heuristic² | 10 | 31,183 | 1,337,160 | 19.1 | 173 | not a security level |

² Queries counted at log2(1/ρ) bits each, as the up-to-capacity proximity conjecture would give;
that conjecture is disproved (ePrint 2025/2046, 2026/782). For comparison only.

**Digest length.** A Merkle commitment binds while no collision is found; with 25-byte digests a
collision takes about 2^100 hash evaluations, the target. Leaves and nodes are Keccak-256 cut to
25 bytes (`stark8::hash::Keccak25`), the cut bytes zero and never sent; the transcript is unchanged.
This is a commitment change and is not part of the pinned set.

**Vyper, the transfer's composition at z.** `evm/vyper` computes H(z) from the claims at z and gz
for the transfer AIR, checked against the Python reference for a token and for ETH
(`evm/tests/test_transfer_ood.py`). The 214 row rules are straight-line code that
`ci/gen_vyper_rules.py` writes from air8's program, in four contracts within 24,576 bytes each.
The periodic columns are straight-line too (`ci/gen_vyper_periodic.py`), in barycentric form over
their 122 nonzero values: one batch inversion of 36 points instead of 512 Horner steps. The
divisors are straight-line as well (`ci/gen_vyper_divisors.py`): every point a literal, the 44
inverses in two batches, one contract each. So are the transitions (`ci/gen_vyper_transitions.py`):
one contract per Poseidon2 lane, and one for the other 33 constraints and the batch by Horner.

| part | gas |
|---|---:|
| 14 periodic columns | 71,856 |
| 49 transition constraints (two Poseidon2 lanes) | 166,888 |
| 214 row rules over 42 row sets | 227,709 |
| divisors, batch inversion, boundary | 237,129 |
