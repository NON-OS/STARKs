# The transfer AIR (format 8), design

The statement is the shielded pool's version 3 (its specification is in the contracts repository): one
transfer, two inputs, three outputs, its own insert, 66 public words. This page fixes how the AIR
proves it on the format 8 engine. It is a design under construction, not a pinned statement.

## 1. Hashes

Poseidon2 over Goldilocks, width 8 (`spec/poseidon2`). A tagged sponge `H_t(x_1..x_k)` starts from
`[0; 8]` with lane 6 = t and lane 7 = k, overwrites lanes 0..3 with each chunk of four inputs (the
last zero-padded) and permutes after each; the output is lanes 0..3. Tags: CM 1, NF 2, NF_DUMMY 3,
NK 4, PK 5. A tree node is the untagged truncated permutation `node(l, r)`, at a fixed height.

| value | definition | permutations |
|---|---|---:|
| nk | `H_NK(sk)`, sk four elements | 1 |
| pk | `H_PK(nk)` | 1 |
| cm | `H_CM(pk, v, a_0..a_4, rho)`, a in five 32-bit limbs | 4 |
| nf | `H_NF(nk, cm, pos)`, pos the leaf position | 3 |
| nf of a dummy | `H_NF_DUMMY(seed, 0, 0, 0, 0, 0)`, nf's shape | 3 |

## 2. Layout

Two Poseidon2 lanes, A and B, side by side (`air8::shield`): block c of each lane is rows 32c to
32c + 31, one permutation, and each permutation's input is set by **row constraints**
(`stark8::stark::rowsets`) on the load row before it: lane by lane a constant (a tag, a length,
zero), the previous output, a witness lane, a register or a public word. The same rule at many
rows is one row set (`shield::expr::Rules`). 2^12 rows, 51 columns, degree 8.

| blocks | lane A | lane B |
|---|---|---|
| 0 to 40 | input 0: nk, pk, cm, 32 levels to R_mem, nf | input 1, the same |
| 41 to 48 | outputs 0 and 1: cm | output 2: cm |
| 49, 50 | node(cm0, cm1) | node(cm2, 0), then the subtree root |
| 51 to 80 | the empty slot up 30 levels to R_old | the subtree root up the same levels to R′ |

Registers (columns constant on every row) carry nk, each input's cm, the five values and the two
dummy flags. A path's bits are summed with doubling weights into the
position, which enters nf (inputs) or must equal n (the insert). A dummy input skips the root
check, has value zero, and takes `H_NF_DUMMY(seed, 0^5)` through the same three permutations.

## 3. Values

Every private value (the two inputs, the three outputs) is range-checked below 2^62 by a bit column
and an accumulator over a 64-row segment (a period-64 periodic selector), its segment end tied to the
value's register. Public values are range-checked by the pool. Conservation: input 0 and the deposit
pay outputs 0 and 1 and the payout; input 1 pays output 2, the fee and the tip.

`air8/tests/transfer.rs`: an honest transfer proves and verifies; every public word the circuit
constrains (the roots, n, both nullifiers, the three commitments, the values, the asset) is
enforced and the rest only bound; a dummy proves and a dummy carrying value does not; an
unbalanced transfer does not.

## 4. Open with the pool's specification

- The hash layouts above, to be confirmed against the wallet.
- The asset rule: input 0 and outputs 0 and 1 in the transfer asset A, input 1 and output 2 in ETH;
  whether an ETH payment folds both equations into one.
- Whether a dummy input may stand in either slot.

## 5. Cost

2^12 rows by 51 columns, degree 8. Two figures, each at its own parameter set, are not to be
compared with each other:

| set | rate | queries | wire | digests | proof bytes | where |
|---|---|---:|---|---:|---:|---|
| format 8, the pinned set | 2^-3 | 54 | version 1 | 32 | 170,653 | `spec/transfer8` |
| the single-transaction measurements | 2^-6 | 26 | compact | 25 | 58,127 | `t1lab`, [22](22-format8-on-chain.md) |

Both clear 100 summed bits; the second trades a larger domain (2^18 points) for fewer queries and
shorter encoding.

**Levers refuted by their own arithmetic.** Leaving FRI's layer 0 uncommitted (the verifier
recomputing it from the rows) needs each trace and composition leaf to hold the eight points of a
fold coset: per query 7 more trace rows (7 × 51 × 8 = 2,856 bytes) and 7 more composition rows
(7 × 27 × 8 = 1,512), against about 600 bytes saved (layer 0's path and leaf, three levels off two
paths): about 3.8 kB more a query. Folding by 16 or 32 grows each FRI leaf to 384 or 768 bytes to
save one or two paths of about 250 bytes. Neither is built.

**WHIR, measured and rejected.** WHIR at the Johnson radius rests on published results: mutual
correlated agreement for Reed–Solomon codes by Bordage, Chiesa, Guan and Manzur (CCC 2026, ePrint
2025/2051), Theorem 5 (Haböck, ePrint 2025/2110, is a sketch only). `t1lab/src/whir` proves and
verifies it and states every round's error (`sound.rs`); `whir_row` runs it beside FRI on one
polynomial of the transfer's proximity test (degree 2^12, rate 2^-6), both at 100 summed bits:

| test | queries per round | bytes |
|---|---|---:|
| FRI, radix 8, three layers (Johnson radius, BCIKS20) | 26 | 28,940 |
| WHIR, k = 4, two rounds (Johnson radius, BCGM) | 26, 18 | 27,738 |
| WHIR, k = 3, three rounds | 26, 21, 17 | 28,795 |
| WHIR, k = 2, four rounds | 26, 24, 21, 19 | 32,307 |

The best saves 1.2 kB, 4% of the proximity test. On the whole transfer proof, composed from
these parts and the measured proof rather than run end to end, about 64,055 bytes against 65,257
(both at final degree 2^3, before the move to 2^6): about 2.66M against 2.69M floor gas. Its rounds keep long paths, since each domain only halves.

