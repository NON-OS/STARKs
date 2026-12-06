# 02. Poseidon

The circuits commit to notes, keys, trees and the inner proof's transcript with one algebraic
permutation over $`\mathbb{F}_p`$. This document defines the permutation, the three functions
built from it (the single-block hash, the two-to-one compression and the domain tag), the AIR
that proves a preimage, and the security margin of the chosen round count against the bounds
of the Poseidon paper [5]. It is for implementers of a second Poseidon (the Solidity contract
is one) and for reviewers of the hash's parameters.

Code references are to `nonos-stark/src/air/poseidon.rs` unless another path is given.

## 1. Parameters

| symbol | value | code |
|---|---|---|
| state width $t$ | 8 | `WIDTH` (line 29) |
| rate $r$ | 4 | `RATE` (line 31) |
| capacity $c$ | 4 elements, 256 bits | $t - r$ |
| S-box | $x \mapsto x^7$ | `sbox7` |
| rounds $R$ | 32, every round full, no partial rounds | `Poseidon::new(5, _)`, $R = 2^5$ |
| linear layer | Cauchy matrix $M$ | `cauchy_mds` |
| round constants | BLAKE3 of a domain string, round and lane | `round_constants` |

The settlement circuits use $\log R = 5$: `POOL_LOG_ROUNDS = 5`
(`stark_proofs/src/shield/note/limbs.rs:7`) and `LOG_ROUNDS = 5`
(`stark_proofs/src/recursion_assembly/inner/params.rs`). The contract
`PoseidonGoldilocks.sol` fixes `FULL_ROUNDS = 32` and `HASH_ROUNDS = 31` and checks known
answers in its constructor, so a wrong constant or a wrong round function fails deployment.

## 2. The S-box

**Proposition 2.1.** $x \mapsto x^7$ is a permutation of $`\mathbb{F}_p`$, and 7 is the smallest
exponent $\alpha \ge 3$ with this property.

*Proof.* A power map $x \mapsto x^\alpha$ permutes $`\mathbb{F}_p`$ if and only if
$\gcd(\alpha, p - 1) = 1$. By the factorisation of $p - 1$ in
[01-field.md](01-field.md), Proposition 3.1, $\gcd(3, p-1) = 3$, $\gcd(5, p - 1) = 5$,
$\gcd(4, p-1) = \gcd(6, p-1) > 1$ because $p - 1$ is even, and $\gcd(7, p - 1) = 1$ because
$7 \nmid p - 1$. $\square$

The Poseidon paper takes $\alpha$ as the smallest integer $\alpha \ge 3$ with
$\gcd(\alpha, p-1) = 1$ [5, §1], which is 7 here.

## 3. The linear layer

**Definition 3.1.** $`M \in \mathbb{F}_p^{8 \times 8}`$ with

```math
M_{ij} = \frac{1}{x_i - y_j}, \qquad x_i = i,\ \ y_j = 8 + j, \qquad 0 \le i, j < 8
```

(`cauchy_mds`, line 278).

**Proposition 3.2.** $M$ is maximum distance separable: every square submatrix is invertible.

*Proof.* The node sets $`\{0, \dots, 7\}`$ and $`\{8, \dots, 15\}`$ are disjoint, and all sixteen
values are distinct modulo $p$. A square submatrix on rows $I$ and columns $J$ is again a Cauchy
matrix, with determinant

```math
\det M_{I,J} = \frac{\prod_{i < i'} (x_{i'} - x_i) \prod_{j < j'} (y_j - y_{j'})}{\prod_{i, j} (x_i - y_j)}
```

(the Cauchy determinant [18]). Every factor is a difference of distinct field elements, so the
determinant is nonzero. A matrix all of whose square submatrices are invertible has branch
number $t + 1 = 9$ [18]. $\square$

## 4. The round function and the permutation

**Definition 4.1.** For round $`r \in \{0, \dots, R-1\}`$ with constants $`c_r \in \mathbb{F}_p^8`$,

```math
\mathrm{round}_r(x) = M \cdot S(x) + c_r, \qquad S(x)_j = x_j^7
```

(`round`, line 62). The permutation is
$`\pi = \mathrm{round}_{R-1} \circ \dots \circ \mathrm{round}_0`$ (`permute`, line 121).

Each round applies the S-box to all eight lanes, then the matrix, then the constants. The
Poseidon specification adds the constants before the S-box [5, §2.3]. The two orders differ by
the constant layer at each end of the permutation: the first S-box acts on the input directly,
and the last round ends with a constant addition. An affine layer at either end of a permutation
is known to every party and does not change the attacks of Section 7.

**Definition 4.2 (round constants).** For round $r$ and lane $j$,

```math
c_{r,j} = \mathrm{le64}\big(\mathrm{BLAKE3}(\texttt{"NONOS-POSEIDON-GOLDILOCKS-RC"} \,\|\, \mathrm{le64}(r) \,\|\, \mathrm{le64}(j))[0..8]\big) \bmod p
```

(`round_constants`, line 292, with the domain string `RC_DOMAIN` of line 41). The rule has no
free parameter beyond the domain string. The Poseidon paper derives its constants from a Grain
LFSR [5, App. E], and this instance does not.

## 5. Functions built on the permutation

Let $`\mathrm{rate}(x) = (x_0, x_1, x_2, x_3)`$ for a state $`x \in \mathbb{F}_p^8`$.

**Compression.** For $`\ell, r \in \mathbb{F}_p^4`$,

```math
\mathrm{compress}(\ell, r) = \mathrm{rate}\big(\pi(\ell \,\|\, r)\big)
```

(`compress`, line 132). This is the node hash of every Poseidon Merkle tree, the note
commitment's building block and the key derivation. It uses all 32 rounds.

**Single-block hash.** For $`m \in \mathbb{F}_p^4`$,

```math
\mathrm{hash}(m) = \mathrm{rate}\big(\mathrm{round}_{R-2} \circ \dots \circ \mathrm{round}_0\,(m \,\|\, 0^4)\big)
```

(`hash`, line 80). It runs $R - 1 = 31$ rounds so that the preimage AIR of Section 6, a trace
of $2^5 = 32$ rows, holds the input in row 0 and the digest in row 31. The capacity starts at
zero, which is the sponge's domain separation. The contract's `HASH_ROUNDS = 31` is the same
count.

Continued in [02-poseidon-2.md](02-poseidon-2.md).
