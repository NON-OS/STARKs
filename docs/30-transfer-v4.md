# 30. The v4 transfer AIR

Status: built and tested (`air8::shield4`, `air8/tests/transfer4.rs`); not yet pinned, and the
on-chain verifiers still verify v3. v4 lets anyone pay a private address from a public wallet in
one transaction with no proof: the pool computes the note's commitment and queues it, and each
transfer inserts up to four queued notes beside its own outputs.

## 1. The note

| value | definition | permutations |
|---|---|---:|
| owner tag t | `H_T(pk, r)`, tag 6, r four lanes fresh a note | 2 |
| cm | `H_CM(t, v, a_0, a_1, a_2)`, the asset in three limbs | 2 |
| nk, pk, nf, a dummy's nf | as v3 ([docs/24](24-transfer-air.md)) | 1, 1, 3, 3 |

The tag has four lanes: at two, a collision (about 2^64 work) opens one note under two keys,
whose nullifiers differ, so the note is spent twice. A token's address is 160 bits, so its id is
three limbs below 2^56, 2^56 and 2^48 (low first), zero for ETH; the AIR refuses a wider limb, so
an address has one encoding. cm is eight inputs, two permutations at rate 4: a single permutation
over six lanes would leave two lanes of capacity, about 2^64 collisions. A payer computes cm on
chain from the recipient's t; `evm/src/Poseidon2.sol` does it in 16,156 gas a permutation.

## 2. The insert

Each transfer inserts one 8-leaf subtree, `[q0, q1, q2, q3, o0, o1, o2, 0]`, at index n (its
first leaf is 8n): the four queue leaves the pool hands it, zero past the count k it takes, then
its three outputs. The subtree costs 7 node permutations; A walks the empty subtree up 29 levels
to R_old and B the subtree root to R′, on the same siblings and bits, whose sum is n.

A block's rule sees only the previous block's two outputs, and the subtree's two halves each
need two nodes below them, so the left half is carried across two blocks in the four
accumulator columns (`layout::CARRY`), which hold between load rows and are free there:

| block | lane A | lane B |
|---|---|---|
| 45 | node(q0, q1) | node(q2, q3) |
| 46 | Q = node(A, B) | |
| 47 | node(o0, o1); Q carried in | node(o2, 0) |
| 48 | R = node(A, B); Q held | |
| 49 | | node(Q, R) |

## 3. Insert-then-spend, and no leaf born spent

An input's path is proved to the public word R_mem, so the pool may accept R_mem = R′, this
proof's own new root: a transfer can spend a note it inserts from the queue. It may never spend
one of its own outputs: each input's position is bounded below 8n + 4 by the range check, which
proves 8n + 3 - pos below 2^61 in a 64-row segment where the input's accumulator holds its
position (`values::bounds`); past it, the difference in the field is about p. A dummy's bound is void.

## 4. Shape and cost

| | v3 | v4 |
|---|---:|---:|
| rows, columns, degree | 2^12, 51, 8 | 2^12, 51, 8 |
| blocks used (of 128) | 78 | 79 |
| row rules, row sets | 214, 42 | 242, 44 |
| public words | 66 | 80 |
| proof bytes at the T1 set (example) | 56,788 | 56,713 |
| prover at the T1 set, grinds aside, four threads | 1.13 s | 1.22 s |

The trace keeps v3's columns and transitions (`shield::air::transitions`), so the prover's time
and the proof's size are v3's; a proof's bytes vary by a few dozen with its multiproofs' overlap.
The 28 new rules (the queue leaves' loads, the carry, the bounds) add an estimated 10k to 20k gas
to the Yul verifier's composition; it is measured when the verifiers are regenerated for v4.

## 5. Public words

v3's order with the asset in three limbs and the words after it moved down two, then the queue:

| words | content |
|---|---|
| 0 to 10 | bound only: chain, pool, payee, counterparty |
| 11, 15, 19 | R_old, R_mem, R′ (four each) |
| 23 | n, the subtree's index |
| 24, 28; 32, 36, 40 | the nullifiers; the outputs' commitments |
| 44 to 47 | fee, tip, the public amounts in and out |
| 48 to 50 | the transfer asset's limbs |
| 51 to 63 | bound only: the ciphertext's hash and the rest |
| 64, 68, 72, 76 | the four queue leaves, zero for an empty slot |

The pool fills the queue words from storage, `queue[head .. head + k]`, so a pay that lands after
the proof is made cannot change them; k goes in calldata, not in the words.

## 6. Tests

`cargo test -p air8 --release --test transfer4`: an honest transfer proves and verifies; each
constrained word (the roots, n, the nullifiers, the outputs' and queue leaves' digests, the
values, the asset's limbs) is enforced and the rest only bound; a dummy proves and a dummy
carrying value does not; a limb past its width is refused; spending queue slot 0 or 3 against R′
proves; spending output 0 or 1 fails on its position bound alone.
