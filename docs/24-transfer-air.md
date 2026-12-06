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

One Poseidon2 lane (`air8::p2`): permutation c occupies rows 32c to 32c + 31, and the transition
between permutations is free on the load row 32c + 31. Each permutation's input is set by **row
constraints** (`stark8::stark::rowsets`) on the load row before it: the rule names, lane by lane, a
constant (a tag, a length, zero), the previous output, a witness column, or a register. A rule that
repeats, such as a tree level, is one set of rows and eight constraints.

Registers are columns constant on every row (one transition each): nk, each input's cm and nf,
each output's cm, the roots, the values. A permutation's output is tied to a register by a row
constraint on its output row; a public word is tied to a register by a boundary.

| block range | work | permutations |
|---|---|---:|
| inputs 0 and 1 | nk, pk, cm, nf or nf_dummy, a 32-level path to R_mem | 2 × 41 |
| outputs 0 to 2 | cm | 12 |
| insert | the subtree root, then 30 levels from R_old with the slot empty and to R′ with it filled | 63 |
| total | | about 157, so 2^13 rows |

Paths read a sibling (four columns) and a direction bit; a weight column doubles each level, so
the bits sum to the position, which enters nf (inputs) or equals n (the insert).

## 3. Values

Every private value (the two inputs, the three outputs) is range-checked below 2^62 by a bit column
and an accumulator over a 64-row segment (a period-64 periodic selector), its segment end tied to the
value's register. Public values are range-checked by the pool. Conservation is a linear relation
among registers.

## 4. Open with the pool's specification

- The hash layouts above, to be confirmed against the wallet.
- The asset rule: input 0 and outputs 0 and 1 in the transfer asset A, input 1 and output 2 in ETH;
  whether an ETH payment folds both equations into one.
- Whether a dummy input may stand in either slot.

## 5. Cost

About 2^13 rows by about 30 columns, degree 8 (x^7 times a selector). On the measuring set of
`t1lab` this gives a proof of about 35 to 45 kB; the single-transaction figures in
[22-format8-on-chain.md](22-format8-on-chain.md) are re-measured on this AIR once it proves.
