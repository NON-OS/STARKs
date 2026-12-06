# 12. Zero-knowledge

Section 4 of the soundness argument: what a proof reveals, and why it reveals nothing else. The
numbering continues [12-soundness.md](12-soundness.md), which holds Sections 1 to 3 and the open
items.

## 4. Zero-knowledge

**Proposition 4.** For the launch point there is a simulator that, given only the public words,
outputs proofs distributed as the prover's proofs, up to:
- $\varepsilon_{\mathrm{RO}} \le Q \cdot 2^{-64}$ for an observer making $Q$ random-oracle
  queries;
- the pseudorandomness of the blinding derivation (Section 4.6);
- the rank condition (R) of Section 4.4: it fails with probability below $2^{-101.6}$, and the
  wallet's per-proof check makes it hold exactly for every proof sent.

The rest of this section proves it. Sections 4.1 to 4.5 cover every value a proof carries, 4.6
gives the simulator, and 4.7 lists the conditions with the code that meets each.

### 4.1 What a proof reveals

| | values | source |
|---|---|---|
| V1 | every committed column at the opened rows: for each of the $q$ queries, the `radix` points of its FRI leaf and each point's successor | the consistency section |
| V2 | every column at $z$ and $g z$, the out-of-domain frame, with the mask pair as one F_p² value $N = M_a + X M_b$ (Section 4.4) | the frame |
| V3 | the composition polynomial at the V1 points and at $z$ | the consistency section, the replay |
| V4 | the DEEP polynomial at the V1 points: FRI layer zero | FRI |
| V5 | FRI layers 1 to 3 at their opened points, and the final layer's 512 coefficients | FRI |
| V6 | Merkle roots, and the sibling digests on every opened path | all trees |
| V7 | the grind nonces | the nonce region |

The periodic columns and their claims at $z$ are fixed by the circuit and carry no witness.

### 4.2 The trace, product and mask columns (V1, V2)

Each committed column is $C = f + r \cdot Z_H$ with $Z_H(x) = x^t - 1$. On the trace domain
$Z_H = 0$, so the constraints see $f$.

| column | $f$ | $r$ |
|---|---|---|
| region | the witness column | degree $d$ |
| product | built from challenges drawn after the region commitment | degree $d$ |
| mask | uniform values on the trace domain, read by no constraint | degree $B - t - 1$ |

So each mask column is a uniform polynomial of degree below $B$. The counts come from
`recursion_assembly::inner::hide_at` and `air::zk::blinding_degree`.

**Count.** Per column, V1 and V2 fix at most

```math
E = \mathrm{radix} \cdot w \cdot q + 2w = 4 \cdot 2 \cdot 19 + 4 = 156
```

base-field linear functionals. V1 gives one per point. V2 gives two per point, since $z \in
\mathbb{F}_{p^2}$.

**Lemma 4.1.** Let $x_1, \dots, x_E$ be the V1 points, which lie off the trace domain, and let V2
be the evaluations at $z, gz$. If $r$ is uniform of degree $d \ge E - 1$ and the $E$ functionals
are independent on polynomials of degree $\le d$, then the V1 and V2 values of $C$ are uniform
and independent of $f$.

*Proof.* The map $r \mapsto$ (V1, V2 of $r Z_H$) is linear. $Z_H$ is nonzero at each point.
Evaluation at $E$ distinct points is surjective on polynomials of degree $\ge E - 1$, and so is
the frame's pair of extension evaluations with them, except when $z$ is a root of a nonzero
polynomial of degree at most $d + 1$: probability at most $(d + 1)/p^2$. A uniform $r$ gives
uniform values, and adding the fixed contribution of $f$ keeps them uniform. $\square$

At the launch point $d = 164 \ge 155$. A mask column has degree $B - 1 \ge 155$ outright. The
product columns satisfy the lemma conditionally on the challenges they depend on, which are
public.

`Shield.Masking` checks the masking count for every shape, not only this one; it is the count,
not the proof of Lemmas 4.1 and 4.2. The blinding
`blinding_degree` draws exceeds the count the lemma needs by nine coefficients for every query
count, window and radix. It stays under the composition bound for every query count up to 91 at
the launch shape. The mask degree covers every such count. The lemma's interpolation step is the
algebra this section proves; the Lean checks the numbers it rests on.

**Checked:** `zk_check`. It evaluates the committed polynomials exactly as the prover builds them,
at fixed points in $\mathbb{F}_p$ and $\mathbb{F}_{p^2}$, over 1,000 pairs of blinding seeds, for
all 34 region columns and both mask columns. Results:

| | value | bound |
|---|---|---|
| equal values within a pair | 0 | 0 |
| correlation | $-0.00015$ | $0.0076$ |
| uniformity, $\chi^2$ over 64 buckets | 55.9 | 119.1 |
| two different spends, largest per-column KS distance | 0.0188 | 0.0335 |

The unblinded control fails every check it should.

### 4.3 What is computed from V1 and V2 (V3, V4)

The composition $H(x)$ is a fixed function of the columns at $x$ and $g x$, the periodic values at
$x$, the public words and the drawn challenges. So its V1 values and $H(z)$ are functions of V1,
V2 and public data.

The DEEP polynomial at a layer-zero point is
$\sum_{j,k} a_{k,j} (C_j(x) - C_j(z_k))/(x - z_k)$ plus the composition and periodic terms, which
is again a function of V1, V2 and public data. A simulator that has sampled V1 and V2 computes V3
and V4 exactly as the verifier does.

### 4.4 FRI beyond layer zero (V5)

V5 is a list of linear functionals $F$ of the DEEP polynomial $D$. $F$ covers FRI layers 1 to 3
at their opened points and the final layer's 512 coefficients.

Continued in [12-zero-knowledge-2.md](12-zero-knowledge-2.md).
