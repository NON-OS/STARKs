# 03. Keys, notes and nullifiers, part 2 of 4

Continued from [03-keys-notes-nullifiers.md](03-keys-notes-nullifiers.md).

## 3. Notes and commitments

**Definition 3.1 (note).** A note is a tuple
$`(v, a, \mathit{spend\_pk}, b)`$ with value $v \in [0, 2^{64})$, asset identifier
$a \in [0, 2^{64})$, owner key $`\mathit{spend\_pk} \in \mathbb{F}_p^4`$ and blinding
$`b \in \mathbb{F}_p^4`$ (`note/limbs.rs:10`).

Its eleven limbs are $`(v_{lo}, v_{hi}, a, \mathit{spend\_pk}_0, \dots, \mathit{spend\_pk}_3, b_0, \dots, b_3)`$ with

```math
v_{lo} = v \bmod 2^{32}, \qquad v_{hi} = \lfloor v / 2^{32} \rfloor
```

(`note/limbs.rs:20`, `Note::limbs`, `NOTE_LIMBS = 11` at
`nonos-stark/src/air/poseidon.rs:34`).

**Definition 3.2 (commitment).** With the public quad
$`q = (v_{lo}, v_{hi}, a, \mathtt{NOTE\_DOMAIN})`$,

```math
\mathit{owner} = \mathrm{compress}(\mathit{spend\_pk}, b), \qquad \mathit{cm} = \mathrm{compress}(q, \mathit{owner})
```

(`note/limbs.rs:36`, `quads`, and `note/parts.rs:33`, `note_parts_broken`).

The nesting follows the deposit. A depositor sends the pool the owner digest and the funds, and
the pool computes the outer compression itself from the value it took into custody
(`ShieldedPool.sol`, `absorb` and `_computeCommitmentWith`). The pool never sees the key or the
blinding, and a depositor cannot commit to a value other than the amount it paid. No operand of
either compression mixes a public limb with a secret one, so the pool's half of the hash is a
function of public data alone.

The circuit proves the two compressions as two depth-one openings and wires the first one's
output, lane by lane, into the right operand of the second (`note/edges.rs:24`, `note_edges`).
Binding one lane would leave three free. The test `test/note_edge.rs` breaks the chain while
keeping each compression honest, and `test/pool_hash.rs`
(`the_commitment_nests_the_owner_under_the_public_quad`) checks the nesting against the pool's
definition.

**Proposition 3.3 (binding).** A prover who opens one commitment to two different notes finds a
collision of $\mathrm{compress}$.

*Proof.* Suppose $\mathit{cm} = \mathrm{compress}(q, \mathit{owner}) = \mathrm{compress}(q', \mathit{owner}')$
for two notes. If $(q, \mathit{owner}) \ne (q', \mathit{owner}')$ this is a collision. Otherwise
$q = q'$ fixes $`v_{lo}, v_{hi}, a`$, and so $v$ because the limb split is injective on
$[0, 2^{64})$, and $\mathit{owner} = \mathit{owner}'$ with
$`(\mathit{spend\_pk}, b) \ne (\mathit{spend\_pk}', b')`$ is a collision of the inner compression.
$\square$

**Proposition 3.4 (hiding).** Model the permutation as a random permutation and let the blinding
be uniform on $`\mathbb{F}_p^4`$. An adversary making $Q$ permutation queries distinguishes the
commitments of two notes with equal public limbs only if one of its queries has
$`(\mathit{spend\_pk}, b)`$ as its input, an event of probability at most $Q / p^4$ per note.

*Proof sketch.* Until that event occurs the adversary has not evaluated the permutation at the
input that defines $\mathit{owner}$, so $\mathit{owner}$ is the truncated output of a random
permutation at an unqueried point, independent of the note's secret half, and $\mathit{cm}$ is
a function of $\mathit{owner}$ and public data. The blinding alone carries
$`4 \log_2 p \approx 256`$ bits of min-entropy. This is a sketch in the random permutation model,
and the model is an assumption about Poseidon. $\square$

The client draws each blinding limb by rejection sampling from its random source
(a uniform draw from the operating system's entropy), so every
limb is uniform on $`\mathbb{F}_p`$.

## 4. Values

Section 4 is its own file, [03-values.md](03-values.md): the 32-bit split, the balance and range
regions, integer conservation, and dummy inputs.

## 5. Nullifiers

**Definition 5.1 (position word).** For a leaf index $i$ and a liveness bit,

```math
\mathrm{pos}(i, \text{live}) = (i,\ 0,\ 0,\ 0), \qquad \mathrm{pos}(i, \text{dead}) = (i,\ \mathtt{DEAD\_DOMAIN},\ 0,\ 0)
```

(`key/domain.rs:31`, `position_word`).

**Definition 5.2 (nullifier).**

```math
t = \mathrm{compress}(\mathit{nk}, \mathit{cm}), \qquad \mathit{nf} = \mathrm{compress}(t, \mathrm{pos}(i, \cdot))
```

(`key/derive.rs:28`, `nullifier`). The pool records each nullifier it sees in
`mapping(bytes32 => bool) nullifierSpent` and refuses a second use (`ShieldedPool.sol`,
`NullifierAlreadySpent`).

Each input has a reason.

**The nullifier key.** $\mathit{nf}$ is computable only by the holder of $\mathit{nk}$. An observer
who knows $\mathit{cm}$ cannot compute the nullifier and so cannot link a spend to the deposit
that created the note. As with hiding, this rests on modelling $\mathrm{compress}$ as a
pseudorandom function keyed by its secret operand. The circuit wires $\mathit{nk}$ from the same
$\mathit{sk}$ that derived the note's $`\mathit{spend\_pk}`$ (`join/bind_key.rs:18`), so only the
owner can produce a nullifier the circuit accepts.

**The commitment.** $\mathit{cm}$ is wired to the commitment the membership proof authenticated
(`join/bind_key.rs:28`). Without the wire a prover spends one note and retires another.

**The leaf index.** Two notes with equal fields have equal commitments, and nothing stops a
depositor from making two such deposits. Without the index their nullifiers would be equal, and
spending one would lock the other forever. With it they differ.

Continued in [03-keys-notes-nullifiers-3.md](03-keys-notes-nullifiers-3.md).
