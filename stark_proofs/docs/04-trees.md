# 04. Trees

A spend proves that each note it retires is in the pool and in the association set. Both are
Merkle trees of depth 32 over the compression of [02-poseidon.md](02-poseidon.md). This document
defines the tree, the frontier the pool keeps instead of the tree, the root window that proofs are
checked against, and the membership argument in the circuit. It closes with the nullifier set: the
pool records spent nullifiers in a mapping, and an indexed Merkle tree for them exists in the code
but is not deployed.

Code references: the pool's tree is `GoldilocksIncrementalTree.sol` in the contracts repository,
the prover's copy is `stark_proofs/src/shield/member/tree.rs`, and the client's is

## 1. The tree

**Definition 1.1 (zeros).** $`Z_0 = (0, 0, 0, 0)`$ and
$`Z_{\ell+1} = \mathrm{compress}(Z_\ell, Z_\ell)`$ for $0 \le \ell < 32$.

$`Z_\ell`$ is the root of an empty subtree of height $\ell$. The pool computes the chain once at
deployment, and the prover and the client compute it at start (`member/tree.rs:28`,
`with_depth`).

**Definition 1.2 (tree).** For leaves $`c_0, \dots, c_{m-1}`$ with $m < 2^{32}$, set
$`N_0(i) = c_i`$ for $i < m$ and $`N_0(i) = Z_0`$ otherwise, and

```math
N_{\ell+1}(i) = \mathrm{compress}\big(N_\ell(2i),\ N_\ell(2i+1)\big).
```

The root is $`N_{32}(0)`$. Leaves are note commitments ([03-keys-notes-nullifiers.md](03-keys-notes-nullifiers.md)),
appended left to right and never removed.

A node whose subtree holds no leaf equals the zero of its height:
$`N_\ell(i) = Z_\ell`$ when $i \cdot 2^\ell \ge m$. `PoolTree::node` returns $`Z_\ell`$ in that case
without hashing (`member/tree.rs:47`).

**Capacity.** The pool admits at most $2^{32} - 1$ leaves (`MAX_LEAVES`). The index of leaf
$2^{32} - 1$ has all 32 bits set, so a carry-driven insert of it would write one frontier entry past
the array. The bound is one below the tree's size so that the last insertion reverts with
`TreeIsFull` before it can do that.

## 2. The frontier

The pool does not store the tree. It stores one node per level.

**Definition 2.1 (frontier).** After $m$ insertions, $`F_\ell`$ is the last value the insertion
algorithm below wrote at level $\ell$.

Insertion of leaf $c$ at index $m$ (`_insertLeafDeferred`): set $v = c$ and $\ell = 0$. While bit
$\ell$ of $m$ is 1, set $`v = \mathrm{compress}(F_\ell, v)`$ and $\ell = \ell + 1$. Then set
$`F_\ell = v`$.

**Lemma 2.2.** After $m$ insertions, for every level $\ell$ with bit $\ell$ of $m$ set,
$`F_\ell = N_\ell(\lfloor m / 2^\ell \rfloor - 1)`$: the frontier holds the complete left subtree at
every level where the count has a one.

*Proof.* By induction on $m$. Inserting at index $m$ climbs the levels where $m$ has
trailing ones. At each of them $`F_\ell`$ is the complete left sibling of the node being built, by the
hypothesis, so the value carried to level $\ell + 1$ is the complete node above. The climb stops at
the lowest zero bit $`\ell^*`$ of $m$, which is the lowest set bit of $m + 1$, and writes the complete
node there. Bits of $m + 1$ above $`\ell^*`$ equal those of $m$, and their frontier entries are
untouched. $\square$

**Proposition 2.3 (fold).** The root of the tree with $m$ leaves is

```math
v_0 = Z_0, \qquad v_{\ell+1} = \begin{cases} \mathrm{compress}(F_\ell, v_\ell) & \text{bit } \ell \text{ of } m = 1 \\ \mathrm{compress}(v_\ell, Z_\ell) & \text{bit } \ell \text{ of } m = 0 \end{cases}, \qquad \mathrm{root} = v_{32}
```

(`_foldFrontier`).

*Proof.* The invariant is $`v_\ell = N_\ell(\lfloor m / 2^\ell \rfloor)`$, the node at level $\ell$
on the path of index $m$, the first empty slot. At $\ell = 0$ that node is the empty leaf $`Z_0`$. If bit $\ell$
of $m$ is 1, the node is a right child and its left sibling is complete, which is $`F_\ell`$ by
Lemma 2.2. If bit $\ell$ is 0, the node is a left child and its right sibling holds no leaf, so it
is $`Z_\ell`$. Either way $`v_{\ell+1}`$ is the parent. At $\ell = 32$ the node is the root. $\square$

The contract tests the fold against sequential insertion bit for bit (`BatchInsert.t.sol`), and
the prover's `PoolTree` computes the same root from stored leaves. Both are checked against the
live pool: the relay rebuilds the published root from the leaf list before proving
("4 pool leaves and 4 association leaves rebuild to the published roots", `prove_inner`).

**Cost.** An insertion hashes once per trailing one of the index, one hash on average. A root is
32 hashes. The pool defers the root to `commitRoot`, so deposits pay the insertion and the root
walk is paid once per publication. Every note appended between two publications shares that root.

## 3. The root window

**Definition 3.1.** The pool keeps the last 128 published roots (`ROOT_WINDOW`) in a ring, with a
mapping for constant-time lookup. `isKnownRoot(r)` holds when $r \neq 0$ and $r$ is in the ring.

A settlement refuses an intent whose note root is not known (`UnknownOrStaleRoot`). The window
lets a proof built against one root settle after other deposits have moved the root.

**Proposition 3.2.** Every root the pool publishes differs from every earlier one, unless
Poseidon has a collision.

*Proof.* The leaf count strictly increases between two publications, and `commitRoot` returns
without publishing when the root did not move. Two trees with different leaf counts differ in at
least one leaf position that is a commitment in one and $`Z_0`$ in the other. Equal roots over
different leaf vectors give a collision at some level. $\square$

The ring evicts by deleting the evicted root from the mapping. That is correct only because roots
do not repeat: a repeated root still inside the window would be deleted by its older copy's
eviction. The same property keeps `commitRoot`, which anyone may call, from flushing the window:
a call that does not move the root does not advance the ring.

## 4. Membership in the circuit

The circuit proves that a spent note's commitment is a leaf of the tree under the published root.

Continued in [04-trees-2.md](04-trees-2.md).
