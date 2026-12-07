# 03. Values

Section 4 of [03-keys-notes-nullifiers.md](03-keys-notes-nullifiers.md), in its own file: how a
note's value is represented so that conservation is a statement about integers and not only about
field elements. The numbering continues that document's.

## 4. Values

### 4.1 Why a value is split at 32 bits

A note's value is a 64-bit integer and a field element holds less: $p < 2^{64}$. The circuit
checks balance with field arithmetic, and a field equation holds modulo $p$. A transfer whose
inputs and outputs agree only modulo $p$ creates money.

**Proposition 4.1.** The single congruence
$`v_{in,0} + v_{in,1} \equiv v_{out,0} + v_{out,1} \pmod p`$ over 64-bit amounts does not imply
integer conservation.

*Proof.* Take $K = 10^{18}$, inputs $1$ and $1$, outputs $2 + K$ and $p - K$. Both outputs are
below $2^{64}$, the input sum minus the output sum is $-p$, and the first output alone exceeds
the inputs. $\square$

This is `Shield.LimbBalance.modular_balance_alone_creates_value` in
`lean/Shield/LimbBalance.lean:64`, closed by `decide`. The Rust test
`value_overflow_test.rs` (`a_transfer_that_balances_only_modulo_p_is_refused`) builds a transfer of
this shape and checks that the wired circuit refuses it.

Carrying a value as two limbs of at most 32 bits each, bounding every limb, and balancing the
two limb sums separately turns the congruences into integer equations. The rest of this section
states the constraints and proves that.

### 4.2 The balance region

The balance region has 7 columns and one row per *leg* (`nonos-stark/src/air/value_balance/air.rs`).
A join-split has six legs, in the fixed order

| row | leg | sign $\sigma$ |
|---|---|---|
| 0, 1 | spent note 0, spent note 1 | $+1$ |
| 2, 3 | created note 0, created note 1 | $-1$ |
| 4 | public amount | $-1$ |
| 5 | fee | $-1$ |
| 6, 7 | padding | $0$ |

(`join/terms.rs:15`, `balance_shape`). The sign is a periodic column (`value_balance/leg.rs:21`),
so it is fixed by the statement. A prover chooses the values on the rows and cannot relabel an
output as an input.

Row $r$ holds $`(S^{lo}_r, \ell_r, h_r, v_r, S^{hi}_r, \kappa_r, \rho_r)`$: the running low sum,
the low limb, the high limb, the recomposed value, the running high sum, the carry cell and the
high limb's room. With the limb base $B = 2^{32}$, the bound $H = 2^{32} - 2$
(`HI_MAX`, `air.rs:31`), the carry offset $3$ (`CARRY_OFFSET`, `air.rs:25`), the periodic sign
$`\sigma_r`$ and the periodic closing selector $`\chi_r`$, the transition constraints are

```math
\begin{aligned}
v_r - \ell_r - B\,h_r &= 0 \\
\rho_r + h_r - H &= 0 \\
S^{lo}_{r+1} - S^{lo}_r - \sigma_r \ell_r &= 0 \\
S^{hi}_{r+1} - S^{hi}_r - \sigma_r h_r &= 0 \\
\chi_r \big(S^{lo}_r - (\kappa_r - 3) B\big) &= 0 \\
\chi_r \big(S^{hi}_r + (\kappa_r - 3)\big) &= 0
\end{aligned}
```

(`air.rs:62`, `transition_impl`, term for term in this order). The boundary constraints set
$`S^{lo}_0 = S^{hi}_0 = 0`$ (`value_balance/spec.rs:42`). The closing selector is one on row 6,
the first row after the six legs, and zero elsewhere (`air.rs:74`, `close_row`). There both sums
are complete:

```math
S^{lo}_6 = \sum_{r<6} \sigma_r \ell_r, \qquad S^{hi}_6 = \sum_{r<6} \sigma_r h_r.
```

### 4.3 The range region

A second region proves that 19 cells of the balance region lie in ranges: for each of the six
legs the low limb, the high limb and the room at 32 bits, and the carry cell at 3 bits
(`value_balance/trace.rs:49`, `ranged`). Each range is a segment of $L$ rows over two columns
$(\mathit{acc}, \mathit{bit})$ (`value_balance/range.rs`) with constraints

```math
\mathit{bit}_r (\mathit{bit}_r - 1) = 0, \qquad (1 - e_r)(\mathit{acc}_r - 2\,\mathit{acc}_{r+1} - \mathit{bit}_r) + e_r (\mathit{acc}_r - \mathit{bit}_r) = 0,
```

where the periodic column $e$ is one on the last row of each segment (`range.rs:62`,
`transition_gen`).

**Lemma 4.2.** If a segment of $L \le 32$ rows satisfies the constraints, its first cell is an
integer in $0, 2^L)$.

*Proof.* Every $`\mathit{bit}_r`$ is 0 or 1. Unrolling from the last row,
$`\mathit{acc}_{\text{first}} = \sum_{i<L} 2^i\,\mathit{bit}_i`$ in $`\mathbb{F}_p`$. The sum is an
integer in $[0, 2^L)$, and $2^L \le 2^{32} < p$, so it is its own canonical representative.
$\square$

Each segment's first cell is wired to the balance cell it bounds (`join/bind_range.rs:11`,
`range_classes`). The wiring is a copy constraint, proved by the permutation argument of
[10-copy-constraint.md. The unit tests
`values_that_fit_their_segments_satisfy` and `a_value_one_past_its_segment_is_refused` in
`range.rs` check the boundary on both sides.

Continued in [03-values-2.md](03-values-2.md).
