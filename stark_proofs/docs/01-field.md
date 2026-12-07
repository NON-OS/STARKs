# 01. The field

Every value the proof system computes with is an element of the Goldilocks field or of its
quadratic extension. This document defines both, proves the identities the arithmetic relies
on, and states the encoding every reader and writer of a proof applies. It is for anyone who
reimplements the arithmetic, audits the reduction, or has to decide whether a byte string is a
valid field element.

Notation follows 00-notation.md. Code references are to
`nonos-stark/src/field/` unless another path is given.

## 1. The base field

**Definition 1.1.** Let

```math
p = 2^{64} - 2^{32} + 1 = 18\,446\,744\,069\,414\,584\,321
```

and let $`\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}`$. Let $\varepsilon = 2^{32} - 1 = 2^{64} - p$.

In code, `P = 0xFFFF_FFFF_0000_0001` and `EPSILON = 0xFFFF_FFFF`
(`element.rs:6`, `element.rs:9`). An element is the type `Fp(u64)` and is held in canonical
form, the unique representative in $[0, p)$ (`element.rs:13`).

The number $p$ is prime. It is the Goldilocks prime used by Plonky2 [12], and any primality
test confirms it.

**Proposition 1.2.** In $`\mathbb{F}_p`$, $2^{64} \equiv \varepsilon$ and $2^{96} \equiv -1$.

*Proof.* $2^{64} = p + (2^{32} - 1) = p + \varepsilon$, so $2^{64} \equiv \varepsilon$. Then
$2^{96} = 2^{32} \cdot 2^{64} \equiv 2^{32}(2^{32} - 1) = 2^{64} - 2^{32} \equiv \varepsilon - 2^{32} = -1$. $\square$

Both identities replace a division in the reduction of a 128-bit product (Section 2).

### 1.1 Reduction of a 64-bit word

`Fp::from_u64(x)` returns $x$ if $x < p$ and $x - p$ otherwise (`element.rs:29`). One
conditional subtraction is enough because $x < 2^{64} = p + \varepsilon < 2p$.

### 1.2 Addition, subtraction, negation

For canonical $a, b$ the sum $a + b$ lies in $0, 2p)$. The code computes the 64-bit overflowing
sum and its carry (`ops.rs:14`):

- if the sum carried past $2^{64}$, the true value is $s + 2^{64} \equiv s + \varepsilon$, and
  $s + \varepsilon$ is already below $p$ because $s = a + b - 2^{64} < 2p - 2^{64} = p - \varepsilon$.
- otherwise one conditional subtraction of $p$ makes the value canonical.

Subtraction (`ops.rs:33`) computes $a - b$ modulo $2^{64}$ with a borrow flag. On a borrow the
overflowed word is $a - b + 2^{64}$, and the field result $a - b + p$ is that word minus
$\varepsilon$. Negation maps $0$ to $0$ and $a \neq 0$ to $p - a$ (`ops.rs:46`).

## 2. Multiplication and the 128-bit reduction

A product of two canonical elements is a 128-bit integer $x < p^2$. The code writes

```math
x = \ell + 2^{64}\,(h_1 \cdot 2^{32} + h_0), \qquad 0 \le \ell < 2^{64},\ 0 \le h_0, h_1 < 2^{32}
```

where `lo` $= \ell$, `hi_hi` $`= h_1`$ and `hi_lo` $`= h_0`$ (`ops.rs:77`).

**Proposition 2.1.** $`x \equiv \ell - h_1 + \varepsilon\, h_0 \pmod p`$.

*Proof.* By Proposition 1.2, $`2^{64} h_0 \equiv \varepsilon h_0`$ and
$`2^{96} h_1 \equiv -h_1`$. $\square$

**Proposition 2.2.** `reduce128` returns the canonical representative of $x$ for every
$x < 2^{128}$.

*Proof.* Follow the code (`ops.rs:83` to `ops.rs:94`).

1. $`t \leftarrow \ell - h_1 \bmod 2^{64}`$. If there is no borrow, $`t = \ell - h_1`$. If there is
   a borrow, the word is $`\ell - h_1 + 2^{64}`$, and the code subtracts $\varepsilon$ to obtain
   $`\ell - h_1 + p`$, congruent to $`\ell - h_1`$. The subtraction does not overflow, because the word is
   at least $`2^{64} - h_1 > 2^{64} - 2^{32} > \varepsilon`$.
2. $`r \leftarrow t + \varepsilon h_0 \bmod 2^{64}`$. The term $`\varepsilon h_0`$ is at most
   $(2^{32} - 1)^2 = 18\,446\,744\,065\,119\,617\,025 < p$. If the sum carries, the true value is
   $r + 2^{64} \equiv r + \varepsilon$, and the code adds $\varepsilon$. That addition cannot carry
   again: after a carry $`r = t + \varepsilon h_0 - 2^{64} < \varepsilon h_0 < 2^{64} - 2^{33} + 2`$,
   so $r + \varepsilon < 2^{64} - 2^{32} + 1 = p$.
3. Without a carry, $r < 2^{64} < 2p$, and one conditional subtraction of $p$ lands in $[0, p)$.
   With a carry, $r + \varepsilon < p$ already.

Every step preserves the residue class by Proposition 2.1, and the result lies in $[0, p)$. $\square$

The proof is held by two tests in `ops.rs`:

| test | what it checks |
|---|---|
| `the_fast_reduction_agrees_with_the_division` | `reduce128` equals `x mod p` on the 144 products of twelve corner words (0, 1, 2, $\varepsilon$, $\varepsilon + 1$, $2^{32}$, $p - 2$, $p - 1$, $p$, $p + 1$, $2^{64} - 1$, $2^{64} - 2$) and on 20,000 pseudorandom products |
| `the_reduction_is_canonical` | the output is below $p$ on 50,000 products near the top of the range |

## 3. The multiplicative group and roots of unity

**Proposition 3.1.** $p - 1 = 2^{32} \cdot 3 \cdot 5 \cdot 17 \cdot 257 \cdot 65537$.

*Proof.* $p - 1 = 2^{64} - 2^{32} = 2^{32}(2^{32} - 1)$, and
$2^{32} - 1 = (2^{16} - 1)(2^{16} + 1) = 3 \cdot 5 \cdot 17 \cdot 257 \cdot 65537$. $\square$

The **two-adicity** of $`\mathbb{F}_p`$ is 32: the multiplicative group contains a subgroup of
order $2^k$ for every $k \le 32$ and none of order $2^{33}$.

**Proposition 3.2.** $7$ generates $`\mathbb{F}_p^{\times}`$.

*Checked by computation.* An element $g$ generates a cyclic group of order $p - 1$ if and only
if $g^{(p-1)/q} \neq 1$ for every prime $q \mid p - 1$. For $g = 7$ and
$`q \in \{2, 3, 5, 17, 257, 65537\}`$ none of the six powers is $1$. The check is a six-line
computation (`pow(7, (p-1)//q, p) != 1`). $\square$

**Definition 3.3.** For $k \le 32$ let $`\omega_k = 7^{(p-1)/2^k}`$ (`fri/domain.rs:16`).

Continued in [01-field-2.md](01-field-2.md).
