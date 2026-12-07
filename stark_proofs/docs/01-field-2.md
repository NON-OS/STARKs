# 01. The field, part 2 of 3

Continued from [01-field.md](01-field.md).

## 3. The multiplicative group and roots of unity, continued

**Corollary 3.4.** $`\omega_k`$ has order $2^k$, and $`\omega_k^{2^{k-1}} = -1`$.

*Proof.* $7$ has order $p - 1$, so $7^{(p-1)/2^k}$ has order $2^k$. Its power $2^{k-1}$ is an
element of order two, and the only element of order two in a field is $-1$. $\square$

The FRI fold pairs each point $x$ of a domain with $-x$, which Corollary 3.4 places in the same
domain (see [08-fri.md).

### 3.1 The trace domain and the evaluation coset

Let $t = 2^{\log t}$ be the trace length. The **trace domain** is $H = \langle g \rangle$ with
$`g = \omega_{\log t}`$. The **evaluation domain** of size $N = 2^{\log N}$ is the coset

```math
D = s \cdot \langle \omega \rangle, \qquad \omega = \omega_{\log N},\ s = 7,
```

with `SHIFT = 7` (`air/prove_ext/setup.rs:17`) and its $j$-th point $s\,\omega^j$
(`setup.rs:61`).

**Proposition 3.5.** $D \cap H = \emptyset$.

*Proof.* Every element of $H$ satisfies $x^t = 1$. For $s\,\omega^j \in D$,
$(s\,\omega^j)^t = s^t\,\omega^{jt}$. If this were $1$, then $s^t \in \langle \omega \rangle$, so
$s^{tN} = 1$ and the order of $s = 7$, which is $p - 1$, would divide $tN \le 2^{64}$. It does
not, because $p - 1$ has odd factors. $\square$

Proposition 3.5 is what makes every divisor $x^t - 1$ in the composition invertible on $D$
(06-composition.md).

The size $N$ follows from the AIR (`air/composition.rs:36`):

```math
B = \operatorname{next\_pow2}(d \cdot t), \qquad N = 2B \cdot 2^{e},
```

where $d$ is the constraint degree and $e$ the point's extra blowup. The FRI rate is
$\rho = B/N = 2^{-(1+e)}$.

## 4. Exponentiation and inversion

`Fp::pow` is square and multiply over the bits of the exponent (`exp.rs:14`). Inversion is
Fermat's little theorem, $a^{-1} = a^{p-2}$ for $a \neq 0$ (`exp.rs:29`).

**Convention 4.1.** `inv(0)` returns $0$. Zero has no inverse, and every caller divides only by
values proved or checked nonzero: points of $D$ minus points of $H$ (Proposition 3.5), $z$
minus points of $H$ (the out-of-domain point is redrawn until it avoids $H$ and $D$, see
07-deep.md), and the differences $i - (8 + j)$ in the Poseidon matrix
([02-poseidon.md](02-poseidon.md)).

## 5. The quadratic extension

**Definition 5.1.** $`\mathbb{F}_{p^2} = \mathbb{F}_p[X]/(X^2 - 7)`$. An element is
$`a = a_0 + a_1 X`$ with $`a_0, a_1 \in \mathbb{F}_p`$, held as the pair `Fp2 { c0, c1 }`
(`ext.rs:23`), with `W = 7` (`ext.rs:19`).

**Proposition 5.2.** $7$ is a quadratic non-residue modulo $p$, so $X^2 - 7$ is irreducible and
$`\mathbb{F}_{p^2}`$ is a field of $p^2 \approx 2^{128}$ elements.

*Proof.* By quadratic reciprocity, since $p \equiv 1 \pmod 4$,
$\left(\frac{7}{p}\right) = \left(\frac{p}{7}\right)$. Modulo 7, $2^3 \equiv 1$, so
$2^{64} \equiv 2$ and $2^{32} \equiv 4$, and $p \equiv 2 - 4 + 1 = -1 \equiv 6$. The squares
modulo 7 are $`\{1, 2, 4\}`$, so $\left(\frac{6}{7}\right) = -1$. A polynomial of degree two
without a root is irreducible, and the quotient by an irreducible polynomial is a field. $\square$

Proposition 3.2 gives a second proof: a generator of $`\mathbb{F}_p^{\times}`$ is never a square.

The operations (`ext.rs:96` to `ext.rs:134`):

```math
(a_0 + a_1 X)(b_0 + b_1 X) = (a_0 b_0 + 7\, a_1 b_1) + (a_0 b_1 + a_1 b_0) X
```

```math
N(a) = a_0^2 - 7\,a_1^2 = (a_0 + a_1 X)(a_0 - a_1 X), \qquad a^{-1} = \frac{a_0 - a_1 X}{N(a)}.
```

**Proposition 5.3.** $N(a) = 0$ if and only if $a = 0$.

*Proof.* If $`a_1 \neq 0`$ and $N(a) = 0$, then $`(a_0/a_1)^2 = 7`$, contradicting Proposition 5.2.
If $`a_1 = 0`$, then $`N(a) = a_0^2`$, which is zero only for $`a_0 = 0`$. $\square$

`Fp2::inv` returns $0$ for $0$ under Convention 4.1 (`ext.rs:86`). `mul_base` scales both
coordinates by a base element (`ext.rs:80`), and the base field embeds as $a \mapsto a + 0X$
(`ext.rs:40`).

### 5.1 Why challenges live in the extension

Every random challenge the verifier draws (the composition and DEEP coefficients, the
out-of-domain point $z$, the FRI folding challenges $`\beta_m`$) is an element of
$`\mathbb{F}_{p^2}`$. The copy-constraint challenges $\beta, \gamma$ of
10-copy-constraint.md are base-field elements, and their soundness
term is bounded there. The error terms in the soundness analysis are of the form
$\deg / |\mathbb{F}|$ (Schwartz and Zippel [7], [8]), which is near $2^{-64+\log \deg}$ over
the base field and near $2^{-128+\log \deg}$ over the extension. The terms are collected in
[12-soundness.md](12-soundness.md).

### 5.2 The tower used by the recursion

The recursive verifier evaluates an inner AIR's constraints on inner extension elements that it
holds as pairs of its own cells. `Ext2<F>` in `tower.rs` is the ring $F[X]/(X^2 - 7)$ over any
base $F$ implementing `Felt`, so the inner constraint code runs unchanged over the pairs. With
$`F = \mathbb{F}_p`$ it is $`\mathbb{F}_{p^2}`$ element for element. See
11-recursion.md.

Continued in [01-field-3.md](01-field-3.md).
