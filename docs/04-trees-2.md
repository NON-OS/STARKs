# 04. Trees, part 2 of 2

Continued from [04-trees.md](04-trees.md).

## 4. Membership in the circuit, continued

**Definition 4.1 (opening).** An opening of leaf $c$ at index $i$ is the sibling list
$`s_0, \dots, s_{31}`$ with $`s_\ell = N_\ell(\lfloor i / 2^\ell \rfloor \oplus 1)`$ and the direction
bits $`d_\ell = \lfloor i / 2^\ell \rfloor \bmod 2`$ (`member/tree.rs:63`, `path`). The walk is
$`w_0 = c`$ and

```math
w_{\ell+1} = \begin{cases} \mathrm{compress}(w_\ell, s_\ell) & d_\ell = 0 \\ \mathrm{compress}(s_\ell, w_\ell) & d_\ell = 1 \end{cases}
```

and the opening is valid when $`w_{32}`$ equals the root.

The membership region (`nonos-stark/src/air/multi_membership/rules.rs`) runs one Poseidon
permutation per level. Each level's first row places the running digest and the sibling in the two
halves of the state by the direction bit,

```math
\mathrm{state}_j = (1 - d)\, w_j + d\, s_j, \qquad \mathrm{state}_{4+j} = (1 - d)\, s_j + d\, w_j, \qquad 0 \le j < 4,
```

and constrains $d(1 - d) = 0$ so that a direction cannot blend the two children
(`rules.rs:65`, `rules.rs:79`). The terminal digest $`w_{32}`$ is wired into the input's live gate,
which requires it to equal the published root when the input is live
([03-values.md](03-values.md), Section 4.6). A dummy input's walk is
not bound to anything.

**The index.** The direction bits are the leaf index, and the nullifier hashes the index as a
scalar. The circuit recomputes the scalar from the bits and wires both ends
(`shield/join/bind_index.rs:16`). Bit 0 is not otherwise on the trace: the bottom direction lives
only in which half of the first state the leaf occupies. The region witnesses it as a bit at the
opening's first row and selects the leaf from the two halves with it (`pin0`,
`multi_membership.rs`), so bit 0 is bound like the others. Without that, a note would retire under
its sibling position with every other constraint satisfied (`Break::ForeignIndex0`,
`test/double_spend.rs`).

**The association set.** The same region proves the spent commitment is a leaf of a second tree,
the association set, under the association root the intent publishes (`ASSOC_ROOT`, words 4 to 7).
The pool checks that root against its registry. The live gate conditions this walk on the same bit.

## 5. The nullifier set

**As deployed.** The pool records nullifiers in `mapping(bytes32 => bool) nullifierSpent`. A
settlement reverts with `NullifierAlreadySpent` if either nullifier of an intent is already
recorded, and records both otherwise. The mapping is exact: a nullifier is spent or it is not, and
the check costs one storage read.

**Indexed Merkle tree (built, not deployed).** A set whose non-membership a circuit could prove
needs more than a mapping. `stark_proofs/src/shield/imt` implements an indexed Merkle tree for
that purpose. It is described here because it is in the
repository, and nothing in the deployed flow uses it.

**Definition 5.1 (leaf).** A leaf is $(v, v', k, e)$: a key $`v \in \mathbb{F}_p^4`$, the next key
$v'$, the next leaf's index $k$, and a flag $e$ set on the leaf with the largest key, where $v'$ must
be zero (`imt/leaf.rs`). The leaf hash is

```math
\mathrm{compress}\big(\mathrm{compress}(v, v'),\ \mathrm{compress}((k, e, \mathtt{IMT\_LEAF\_DOMAIN}, 0),\ 0^4)\big)
```

with $`\mathtt{IMT\_LEAF\_DOMAIN} = \mathtt{0x494D544C}`$ (`imt/hash.rs`, `leaf_hash`). The empty set
is one sentinel leaf with key zero and $e = 1$.

**Definition 5.2 (order).** Keys compare as the 256-bit integer $`\sum_j v_j\, 2^{64 j}`$, which is
the `uint256` order of the `bytes32` encoding of [03-keys-notes-nullifiers.md](03-keys-notes-nullifiers.md),
Section 7 (`imt/order.rs`, `cmp`). Every limb is canonical, so the two orders agree.

**Proposition 5.3 (non-membership).** If the leaves form a chain sorted by key, then a key $u$ is
absent if and only if some leaf $L$ satisfies $L.v < u$ and either $L.e = 1$ or $u < L.v'$.

*Proof.* In a sorted chain each key other than the largest is followed by the next larger key.
If $u$ is absent, let $L$ be the leaf with the largest key below $u$, which exists because the
sentinel's key is zero and $u$ is not. Either $L$ is last, or its successor's key is above $u$
because it is not below and not equal. Conversely, a leaf with $L.v < u < L.v'$ leaves no room for
$u$ between two consecutive keys, and a last leaf with $L.v < u$ has no key above it. $\square$

Both bounds are strict (`imt/order.rs`, `excludes`): $u = L.v$ and $u = L.v'$ are keys in the set,
and each has its own test.

**Insertion.** A batch of keys is sorted first, so that each key's low leaf is either a leaf
already in the tree or the key inserted just before it (`imt/insert.rs`, `chain`). Strict sorting
excludes duplicates. The fold then checks that no two keys update the same leaf
(`writes_are_distinct`), because two keys in one gap validated against the pre-batch tree would
both write the same low leaf, and the fold would lose one of the writes.

## 6. Tests

| property | test |
|---|---|
| the zeros chain | `test/tree_zeros.rs` |
| batch insertion equals sequential insertion (contract) | `BatchInsert.t.sol` |
| the published roots rebuild from the leaves | `prove_inner` against the live pool, `test/live_pool.rs` |
| a note not in the tree is refused | `test/membership.rs`, `test/published_root.rs` |
| a note outside the association set is refused | `test/unlisted.rs`, `test/membership_scope.rs` |
| the index in the nullifier is the walked index, bit 0 included | `test/double_spend.rs` |
| indexed-tree bounds, last leaf and batch insertion | `imt/test/bounds.rs`, `last.rs`, `insert.rs`, `merge.rs`, `kat.rs` |

## 7. Open items

- The indexed Merkle tree is not deployed, and no circuit proves non-membership in it. The pool's
  mapping is the nullifier set.
- `imt/mod.rs` names `spec/nullifier-imt.md` as its specification, and that file is not in the
  repository.
