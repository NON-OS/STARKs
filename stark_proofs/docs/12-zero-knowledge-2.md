# 12. Zero-knowledge, part 2 of 3

Continued from [12-zero-knowledge.md](12-zero-knowledge.md).

### 4.4 FRI beyond layer zero (V5), continued

**The mask pair is one F_p² polynomial.** The two mask columns $M_a, M_b$ (columns 42 and 43) are
uniform base-field polynomials of degree below $B$. So

```math
N = M_a + X M_b, \qquad X^2 = 7,
```

is a uniform polynomial in $\mathbb{F}_{p^2}[x]$ of degree below $B$: $(M_a, M_b) \mapsto N$ is a
bijection, because $\{1, X\}$ is a basis of $\mathbb{F}_{p^2}$ over $\mathbb{F}_p$.

On the launch transcript the frame opens $N$ and not $M_a, M_b$ apart. In each window row $k$:
- slot $a$ carries $N(z_k)$;
- slot $b$ carries zero, which the verifier requires;
- DEEP gives column $b$ the coefficient $X a_k$, with $a_k = \alpha^{44k + 42}$ column $a$'s.

The code is `replay_pre::mask_pair_frame`, `mask_pair_canonical` and `mask_pair_coeffs`, applied by
the prover, the verifier and every replay. So the mask's part of $D$ is

```math
D_M = \sum_{k \in \{0,1\}} a_k \, \frac{N(x) - N(z_k)}{x - z_k},
```

and $D = D_W + D_M$, with $D_W$ everything else.

**Lemma 4.3 (F_p²-linearity).** Everything the proof reveals about the mask is
$\mathbb{F}_{p^2}$-linear in $N$:
- its values at the 152 opened rows and successors, the pair $(M_a(x), M_b(x))$ being $N(x)$ for
  base-field $x$;
- $N(z_k)$;
- $F(D_M)$.

*Proof.* Evaluation at a point is linear, $Q_{z}(N) = (N - N(z))/(x - z)$ is linear in $N$, and
FRI's folds and openings are $\mathbb{F}_{p^2}$-linear in $D$. $\square$

Let $A$ be the mask's openings: 152 row values and $N(z_0), N(z_1)$, 154 functionals over
$\mathbb{F}_{p^2}$. Let $L_0$ be FRI layer zero.

The simulator samples $D^*$ uniformly among polynomials of degree below $B - 1$ that take the
layer-zero values it has already fixed. Its V5 is then uniform on $F(D^*_0) + F(\ker L_0)$, where
$D^*_0$ is any polynomial with those values.

**Condition (R).** $\dim_{\mathbb{F}_{p^2}} F(\ker A) = \dim_{\mathbb{F}_{p^2}} F(\ker L_0)$,
with $\ker A$ taken over $N$ and $\ker L_0$ over all $D$.

**Lemma 4.2.** Under (R), conditioned on V1 to V4, the real V5 is distributed exactly as the
simulator's.

*Proof.* Given the openings, $N$ is uniform on a coset of $\ker A$, so $F(D_M)$ is uniform on
$F(D_{M,0}) + F(\ker A)$.

For $N \in \ker A$, $N$ vanishes at the V1 points and at $z_k$, so $D_M$ vanishes at every
layer-zero point. Hence $F(\ker A) \subseteq F(\ker L_0)$, and (R) makes the two equal.

The real V5 is $F(D_W + D_M)$, uniform on $F(D_W + D_{M,0}) + F(\ker L_0)$. The real $D$ and
$D^*_0$ agree at layer zero, so this is the simulator's affine space. $\square$

**The bound on (R) failing.** Write the matrix $[A; F]$ in the monomial basis $N = x^i$,
$i < B = 2^{17}$. Its entries are polynomials over $\mathbb{F}_{p^2}$ in the challenges
$z, \alpha, \beta_0, \dots, \beta_3$:

| rows | count | depends on | degree at most |
|---|---|---|---|
| $A$, the opened rows | 152 | nothing: the points are fixed by the positions | 0 |
| $A$, $N(z_k)$ | 2 | $z$ | $B - 1$ |
| $F$, layers 1 to 3 and the final layer | 740, rank 664 | $z$ through $Q_{z_k}(x^i)$; $\alpha$ through $a_k$, exponent at most 86; the betas, 3 per layer | $e = (B - 1) + 86 + 12 = 131{,}169$ |

(R) holds when a square minor of size $154 + 664 = 818$ is nonzero. The determinant has degree at
most

```math
2(B - 1) + 664 \, e = 262{,}142 + 87{,}096{,}216 = 87{,}358{,}358 < 2^{26.38}.
```

It is a nonzero polynomial: `zk_fri_rank` and `zk_h6` find the full rank on real proofs. By
Schwartz-Zippel over $\mathbb{F}_{p^2}$, for challenges drawn uniformly by the random oracle, and
positions that do not collide:

```math
\varepsilon_R \le \frac{87{,}358{,}358}{p^2} < \frac{2^{26.38}}{2^{127.99}} = 2^{-101.6}.
```

That bound is for challenges drawn at random over positions in general position. It is not the
rate at which (R) fails, because one class of positions makes it fail for every challenge.

**The collision class.** Let query $A$ open the layer-zero coset $C_A$, and its successor rows
$g C_A$, which is again a coset of the fourth roots of unity. Its fourth power is one point $s_A$
of the layer-one domain. If $s_A$ lies in another query $B$'s layer-one leaf and is not $B$'s own
point, (R) fails:
- every $N \in \ker A$ vanishes on $g C_A$, because the mask columns are opened at every row and
  its successor, so all four components of $D_M$ vanish at $s_A$ and the folded value there is
  zero for every $\beta_0$;
- the simulator's $D^*$ is fixed only on layer zero, and the leaf value at $s_A$ is one of its free
  values.

For $q$ queries it has probability at most $3 q (q - 1) / 2^{21} = 1{,}026 / 2^{21}$, about one
proof in 2,044. When $s_A$ is $B$'s own point both sides vanish there and (R) is unaffected. The
per-proof check refuses the class and the wallet proves again, so the class costs time, not
privacy. `zk_rank_test` places the queries by hand and shows all three cases.

**Lemma 4.4 (general position).** Outside the collision class, and with distinct leaves at every
layer, the minor is a nonzero polynomial in the challenges.

*Proof.* It is enough to exhibit one assignment where (R) holds. Take $\beta_m = 0$ for every
layer, so each fold keeps one component: writing $D(x) = \sum_{i<4} x^i h_i(x^4)$, layer one is
$h_0$, and every value FRI reveals past layer zero is a functional of $h_0$. The simulator's
space projects onto $\{h_0 : h_0(Y_0) = 0\}$, with $Y_0$ the queries' layer-one points. The
mask's space $\ker A$ projects onto the same set with $h_0(S) = 0$ added, $S$ the points $s_A$,
because the components $h_1, h_2, h_3$ still meet the remaining constraints, one evaluation away
from the domain for the DEEP pole, with room to spare. So (R) needs no revealed functional to
involve $h_0$ at a point of $S$. Layer one reveals $h_0$ only on the queries' leaves, which the
class excludes. Deeper layers and the final polynomial are functions of the layer-two
components of $h_0$. The polynomial $x \, r(x^4)$ with $r$ vanishing on the fourth powers of every
opened leaf has zero layer-two components, vanishes on every opened leaf, and is nonzero at a
point of $S$ outside the leaves. So the evaluations at $S$ are independent of everything revealed,
and dropping them costs no rank. Each degree used stays below $B / 4^4 = 512$, far above the 19
queries. $\square$

Continued in [12-zero-knowledge-3.md](12-zero-knowledge-3.md).
