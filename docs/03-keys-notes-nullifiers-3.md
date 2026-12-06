# 03. Keys, notes and nullifiers, part 3 of 4

Continued from [03-keys-notes-nullifiers-2.md](03-keys-notes-nullifiers-2.md).

## 5. Nullifiers, continued

**Proposition 5.3.** For a fixed note, distinct leaf indices give distinct nullifiers unless
$\mathrm{compress}$ has a collision. For a fixed leaf index, the nullifier is a function of the
note and $\mathit{nk}$.

*Proof.* The second claim is the definition. For the first, the position words
$\mathrm{pos}(i, \cdot)$ and $\mathrm{pos}(i', \cdot)$ differ in lane 0 for $i \ne i'$, both are
canonical because $i < 2^{32} < p$ in a tree of depth 32, and equal outputs of the second
compression on different inputs are a collision. $\square$

The index in the nullifier must also be the index the membership proof walked. A prover who
keeps the note, the key and the membership honest and moves only the scalar would retire one note
under two indices, which is a double spend. The circuit recovers the scalar from the membership
path's direction bits and wires the result into the cell the fourth compression absorbs
(`join/bind_index.rs:16`, `index_classes`). Bit 0, the leaf's own left or right, gets its own
wire because the higher directions leave it free. The tests `test/double_spend.rs`
(`a_note_cannot_be_retired_under_a_foreign_index`, with `Break::ForeignIndex` and
`Break::ForeignIndex0` at `key/parts.rs:29` and `key/parts.rs:53`) break each binding
separately.

**The dead lane.** The pool retires both nullifiers of every payment, because no public word says
which input was a dummy and a word that did would publish how many notes each payment spent. A
dummy's nullifier must land where no note's can. Lane 1 of its position word is
$`\mathtt{DEAD\_DOMAIN}`$ where a note's is zero, and the live gate forces the lane from the bit:

```math
\delta + \lambda\,\mathtt{DEAD\_DOMAIN} - \mathtt{DEAD\_DOMAIN} = 0
```

(`live_gate/air.rs:113`), with the lane cell $\delta$ wired from the key region into the gate
(`join/bind_publics.rs:73`). For $\lambda = 1$ this gives $\delta = 0$, for $\lambda = 0$ it gives
$`\delta = \mathtt{DEAD\_DOMAIN}`$.

**Proposition 5.4.** A dummy's nullifier equals a live note's nullifier only through a collision
of $\mathrm{compress}$.

*Proof.* The two final compressions absorb position words that differ in lane 1. $\square$

`test/nullifier_domain.rs` checks both directions: `a_dummy_cannot_hash_its_nullifier_as_a_note_does`
and `the_same_dummy_with_its_own_lane_is_accepted`. The client makes each dummy a fresh note of
value zero with a fresh blinding, so its commitment, and so its
nullifier, is new each time and a burned dummy never blocks a later payment.

## 6. The note life cycle

```mermaid
stateDiagram-v2
  [*] --> Committed: deposit or payment output
  Committed --> Rooted: commitRoot over the leaf
  Rooted --> Spent: nf recorded by the pool
  Spent --> [*]
```

A commitment is appended to the note tree when the pool accepts it
([04-trees.md](04-trees.md)). It becomes spendable when a root that contains it is committed,
because the circuit proves membership against a published root. It is spent when its nullifier is
recorded. The leaf stays in the tree forever, and nothing on chain links the leaf to the
nullifier.

## 7. Byte encodings and canonicality

**Digest.** A digest is carried as a `bytes32` holding the big-endian 256-bit integer
$`\sum_{k} d_k\, 2^{64k}`$: bytes 0 to 7 are limb 3 and bytes 24 to 31 are limb 0, each big-endian
The prover's outputs use the same order
(`key/derive.rs:48`, the test helper `limbs`, and the sealing step of the relay that packs a
leaf as limb 3 first). The pool's commitment preimage `pub` word packs
$`v_{lo} + 2^{64} v_{hi} + 2^{128} a + 2^{192}\,\mathtt{NOTE\_DOMAIN}`$, which is the public quad in
the same order (`ShieldedPool.sol`, `_computeCommitmentWith`).

**Note.** The client serialises a note as 80 bytes: value (8), asset (8), $`\mathit{spend\_pk}`$
(32) and blinding (32), integers big-endian and digests as above.

**Canonicality.** A field element has one encoding, the integer in $[0, p)$. Every boundary where
bytes become field elements refuses the others:

| boundary | rule | code |
|---|---|---|
| pool, deposit | owner digest canonical, amount at most `MAX_VALUE` | `ShieldedPool.sol`, `absorb` |
| pool, public words | every limb and scalar word $< p$ | `PublicWords.sol`, `NonCanonicalLimb` |

The Rust constructor `Fp::from_u64` reduces a value $x \ge p$ to $x - p$
(`nonos-stark/src/field/element.rs:30`). It is used on values that are already canonical or
range-limited, such as limbs below $2^{32}$ and domain constants, and it is not a parsing
boundary.

A non-canonical encoding would matter in two places. Two byte strings for one nullifier would
let one note be recorded as spent under two keys of `nullifierSpent`. Two encodings of one
public word would let a proof verify against calldata that means something else. Both are
closed by the pool's checks above.

## 8. Vectors and tests

The file `spec/shield-key-hierarchy.json` holds three cases, each with
$\mathit{sk}$, $`\mathit{spend\_pk}`$, $\mathit{nk}$, value, asset, blinding, $\mathit{owner}$,
$\mathit{cm}$, leaf index, $\mathit{nf}$ and the dead nullifier. The values are $1{,}000$,
$5{,}000{,}000$ and $2^{32} - 1$, the last one at the edge of the low limb. Three programs check
them:

| side | test |
|---|---|
| Rust, emitter | `stark_proofs/src/bin/emit_key_vector.rs` writes the file |
| Rust, circuit | `test/key_vector.rs`, `the_circuit_derives_the_published_vector` |
| Solidity pool | the constructor self-test compares the pool's commitment with the vector |

`key/derive.rs:69` (`the_live_note_derives_from_its_secret`) pins a note that exists on the test
network.

The refusal tests for this document, each of which breaks one binding and checks that the wired
circuit refuses: `test/mints.rs`, `test/burns.rs`, `test/cross_asset.rs`,
`test/double_spend.rs`, `test/foreign_key.rs`, `test/not_owner.rs`, `test/owns.rs`,
`test/note_edge.rs`, `test/nullifier_domain.rs`, `test/one_note.rs` and `value_overflow_test.rs`.

Continued in [03-keys-notes-nullifiers-4.md](03-keys-notes-nullifiers-4.md).
