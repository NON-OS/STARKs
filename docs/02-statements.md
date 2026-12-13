# 2. The statements

Two statements are proved in format 8, each an AIR in `air8/` with its own public words. A verifier
builds the AIR from the words; nothing in a proof names them.

## 2.1 Attestation (`air8::attest`, 9 words)

Under root R, the leaf of context digest D with kind K is one of 256 slots.

| words | content |
|---|---|
| 0 to 3 | R, the root of the tree |
| 4 to 7 | D, the four little-endian words of the digest, each reduced |
| 8 | K: 0 kernel, 1 capsule, 3 bootloader |

The leaf is `compress([NONOSLV3, d0, d1, d2], [d3, K, 0, 0])` and each of the 8 levels
`compress(node, sibling)`, or `compress(sibling, node)` when the node is the right child. 2^9 rows,
16 compressions of 32 rounds. A boot or spawn gate computes the words from the bytes it is about to
run and calls `nox_verify::format8::verify_attestation`.

## 2.2 Transfer (`air8::shield`, 80 words)

One shielded transfer: two inputs spent, three outputs created, up to four queued public payments
inserted with them, values balanced per asset.

**Notes.** The hashes are in `air8/src/shield/hash.rs` and `ref/shield.py`. Keys and nullifiers
are a tagged Poseidon2 sponge H: lane 6 the tag, lane 7 the input count, lanes 0 to 3 overwritten
by each chunk of four inputs (the last zero-padded) and a permutation after each; the digest is
lanes 0 to 3. The owner tag and the commitment are one truncated permutation each,
`compress(l, r)`, the first four lanes of `perm(l ‖ r)`, as a tree node is.

| value | definition | tag | permutations |
|---|---|---:|---:|
| nk | `H(sk)` | 4 | 1 |
| pk | `H(nk)` | 5 | 1 |
| owner tag t | `compress(pk, [r_0, r_1, r_2, 6])`, r three lanes, fresh a note | lane 7 | 1 |
| cm | `compress(t, [v, a_0, a_1, a_2 + 2^48])` | lane 7 | 1 |
| nf | `H(nk, cm, pos)` | 2 | 3 |
| the nf of a dummy | `H(seed, 0, 0, 0, 0, 0)` | 3 | 3 |

The asset is three limbs of its address, below 2^56, 2^56 and 2^48, low first, all zero for ETH;
the AIR refuses a wider limb, so an address has one encoding and the input of a commitment reads
back as one value and one asset. Lane 7 keeps the two apart: in the owner tag it is 6, in a
commitment `a_2 + 2^48` lies in [2^48, 2^49). A tree node is untagged, and a membership path is
exactly 26 levels, so no node is read as a leaf. All three rest on one assumption: two inputs with
the same first four output lanes cost about 2^128 to find. So does the binding of the owner tag:
opening one note under two keys, whose nullifiers would differ, is such a collision. A payer who
knows the t of a recipient computes cm for a public payment without a proof; the pool computes it on
chain (`commit` in `evm/src/Poseidon2.sol`, 15,784 gas).

```mermaid
flowchart LR
    SK["sk"] -->|"H, tag 4"| NK["nk"]
    NK -->|"H, tag 5"| PK["pk"]
    PK --> T["owner tag t<br/>compress(pk, [r_0, r_1, r_2, 6])"]
    R["r, three lanes,<br/>fresh a note"] --> T
    T --> CM["cm<br/>compress(t, [v, a_0, a_1, a_2 + 2^48])"]
    VA["value v, asset limbs a_0, a_1, a_2"] --> CM
    NK --> NF["nf = H(nk, cm, pos), tag 2"]
    CM --> NF
    POS["pos, the leaf index"] --> NF
    SEED["seed of a dummy"] -->|"H, tag 3"| NFD["nf of a dummy<br/>H(seed, 0, 0, 0, 0, 0)"]
```

**The tree.** Binary over four-lane digests, depth 26, `node(l, r)` the first four lanes of
`perm(l ‖ r)`, the zero leaf [0, 0, 0, 0] (`spec/poseidon2/vectors.json` holds the empty tree at
every height). Each transfer inserts one 8-leaf subtree at index n, its first leaf 8n:

    [q0, q1, q2, q3, o0, o1, o2, 0]

the four queue leaves the pool hands it (zero past the count k it takes), then the three outputs.

**Public words.**

| words | content | in the circuit |
|---|---|---|
| 0 to 10 | the binding words of the pool | bound by the transcript only |
| 11, 15, 19 | R_old, R_mem, R′ (four each) | R_old: the root of the empty slot; R_mem: the path of each input; R′: that of the subtree |
| 23 | n | the index of the insert, from its path bits |
| 24, 28 | the two nullifiers | constrained |
| 32, 36, 40 | the commitments of the three outputs | constrained |
| 44 to 47 | fee, tip, public amount in, public amount out | below 2^61, in the balance |
| 48 to 50 | the limbs of the transfer asset | in the commitments of input 0 and outputs 0 and 1 |
| 51 to 63 | binding words (the hash of the ciphertext and the rest) | bound by the transcript only |
| 64, 68, 72, 76 | the four queue leaves | the first four leaves of the subtree |

The statement absorbed is `NONOS-TRANSFER-8-V4` followed by the 80 words, eight bytes each,
big-endian.

```mermaid
flowchart LR
    subgraph IN["two notes in"]
        I0["input 0<br/>transfer asset"]
        I1["input 1<br/>ETH"]
    end
    subgraph OUT["three notes out"]
        O0["output 0<br/>transfer asset"]
        O1["output 1<br/>transfer asset"]
        O2["output 2<br/>ETH"]
    end
    RMEM["R_mem, words 15 to 18"]
    I0 -->|"26-level path, or none for a dummy"| RMEM
    I1 -->|"26-level path, or none for a dummy"| RMEM
    I0 --> N0["nullifier, word 24"]
    I1 --> N1["nullifier, word 28"]
    O0 --> C0["cm, word 32"]
    O1 --> C1["cm, word 36"]
    O2 --> C2["cm, word 40"]
    I0 -. "with the deposit, pays outputs 0 and 1 and the payout" .-> O0
    I1 -. "pays output 2, the fee and the tip" .-> O2
    AM["fee, tip, public amount in and out<br/>words 44 to 47, each below 2^61"]
    AS["transfer asset limbs, words 48 to 50"]
    AM --> BAL["balance per asset"]
    AS --> BAL
    Q["queue leaves q0 to q3<br/>words 64, 68, 72, 76"] --> SUB["8-leaf subtree at index n, word 23<br/>[q0, q1, q2, q3, o0, o1, o2, 0]"]
    C0 --> SUB
    C1 --> SUB
    C2 --> SUB
    SLOT["the empty slot at n"] -->|"walks to"| ROLD["R_old, words 11 to 14"]
    SUB -->|"walks the same siblings to"| RNEW["R′, words 19 to 22"]
    BIND["binding words 0 to 10 and 51 to 63<br/>bound by the transcript only"]
    ST["NONOS-TRANSFER-8-V4 and the 80 words<br/>absorbed into the transcript"]
    RMEM --> ST
    ROLD --> ST
    RNEW --> ST
    N0 --> ST
    N1 --> ST
    AM --> ST
    AS --> ST
    Q --> ST
    BIND --> ST
```

**What it proves.**

- Input i is a note of the spender (nk, pk, t from r, cm) at a position whose 26-level path
  reaches R_mem, and its nullifier is published; a dummy input skips the path, has value zero and
  publishes `H_NF_DUMMY(seed, 0^5)`.
- The commitment of each output is cm of its owner tag, value and asset.
- The empty 8-leaf slot at n walks to R_old, and the subtree walks the same siblings to R′.
- Every value is below 2^61, so six of them sum below p and conservation in the field is
  conservation in the integers. Input 0 and the deposit pay outputs 0 and 1 and the payout in the
  transfer asset; input 1 pays output 2, the fee and the tip in ETH; when the transfer asset is
  ETH the two balance as one.
- The position of each input is below 8n + 4: a transfer may spend a queue leaf it inserts, against
  R_mem = R′, but never one of its own outputs.

**The pool side.** It accepts R_old as its current root and R_mem in its root history or equal
to R′; fills the queue words from `queue[head .. head + k]` (so a payment landing after the proof
is made cannot change them) and advances head by k; records both nullifiers; advances n.

**Layout.** 2^11 rows by 51 columns, degree 8: two Poseidon2 lanes of eight columns, one
permutation a 32-row block, 62 of the 64 blocks used; witness lanes, path bits, position
accumulators, registers held on every row, and a range-check column pair (`air8/src/shield/layout.rs`).
The input of a block is set by row constraints on the load row before it. 49 transitions, 251 row
rules in 37 row sets and one boundary: 301 constraints. The left half of the subtree is carried across
two blocks in the accumulator columns, which hold between load rows (`air8/src/shield/insert.rs`).
