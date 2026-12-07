# 03. Values, part 2 of 2

Continued from [03-values.md](03-values.md).

### 4.4 Integer conservation

**Theorem 4.3 (limb-wise conservation).** Suppose every leg satisfies
$`0 \le \ell_r < 2^{32}`$ and $`0 \le h_r \le 2^{32} - 2`$, the carry $`c = \kappa_6 - 3`$ satisfies
$0 \le c + 3 < 8$, and the two closing constraints hold in $`\mathbb{F}_p`$. Then, as integers,

```math
v_0 + v_1 = v_2 + v_3 + v_4 + v_5, \qquad v_r = \ell_r + 2^{32} h_r.
```

*Proof.* Write $`L = \ell_0 + \ell_1 - \ell_2 - \ell_3 - \ell_4 - \ell_5`$ and
$`H' = h_0 + h_1 - h_2 - h_3 - h_4 - h_5`$ as integers. The closing constraints say
$L - cB \equiv 0$ and $H' + c \equiv 0 \pmod p$. By the bounds,
$-2^{34} < L < 2^{33}$ and $-3 \le c \le 4$, so $|L - cB| < 2^{34} + 2^{35} < p$, and a
multiple of $p$ that small is zero: $L = cB$. In the same way $|H' + c| < 2^{35} < p$ gives
$H' = -c$. Then $L + B H' = cB - cB = 0$, which is the statement. $\square$

This is `limbwise_conservation` in `lean/Shield/LimbBalance.lean:39`, stated with the two
closing constraints as congruences $(\,\cdot\,) = k p$ and closed by `omega`. The companion
`the_carry_fits_three_bits` (line 52) shows that the honest carry lies in $[-3, 1]$, so an
honest transfer always has a witness: the low sum lies in $(-2^{34}, 2^{33})$ and is a multiple of
$2^{32}$ when the transfer balances. The prover computes it as $\lfloor L / 2^{32} \rfloor + 3$
(`value_balance/trace.rs:38`).

**Corollary 4.4.** Every value in the balance region is at most $p - 2$, and its field value and
integer value agree.

*Proof.* $v = \ell + 2^{32} h \le (2^{32} - 1) + 2^{32}(2^{32} - 2) = 2^{64} - 2^{32} - 1 = p - 2$.
$\square$

This is `a_bounded_value_is_below_p` (line 25). The room column is what bounds the high limb:
$h \le 2^{32} - 2$ holds because $\rho = H - h$ is range-checked to $[0, 2^{32})$, and a high limb
of $2^{32} - 1$ would make $\rho = -1 = p - 1$.

### 4.5 How the values reach the rest of the circuit

The balance region sums numbers, and the wiring says which numbers. For each note leg the low
and high limb cells are wired to lanes 0 and 1 of that note's public quad
(`join/bind_note.rs:19`), so the limbs summed are the limbs committed. The public amount and the
fee are wired to their public words through the recomposed value $`v_r`$ in column 3
(`join/bind_publics.rs:86`). All four notes' asset limbs are one wiring class, and the first
input's is wired to the public asset word (`join/bind_asset.rs:17`,
`join/bind_publics.rs:88`), so a transfer moves one asset. Conservation per asset in a swap
needs a different region, and none exists.

### 4.6 Dummy inputs

A payment with one note spends a dummy beside it. The live gate of each input
(`nonos-stark/src/air/live_gate/air.rs`) holds a bit $\lambda$, the input's two value limbs
$(\ell, h)$ wired to its balance row (`join/bind_publics.rs:42`), and a witnessed inverse
$\iota$, with

```math
\lambda(\lambda - 1) = 0, \qquad \lambda - (\ell + B h)\,\iota = 0, \qquad (1 - \lambda)\,\ell = 0, \qquad (1 - \lambda)\,h = 0,
```

and the membership equalities of the input multiplied by $\lambda$ (`air.rs:71`). A live input
must reach the published roots. A dead one must be worth zero in both limbs.

**Proposition 4.5.** An input worth $p$ as an integer is refused.

*Proof.* Its limbs are $\ell = 1$ and $h = 2^{32} - 1$, since $p = (2^{32} - 1) 2^{32} + 1$.
Its room is $-1$, which fails the range region (Corollary 4.4). Independently, if $\lambda = 0$
the constraint $(1 - \lambda)\ell = 0$ fails, and if $\lambda = 1$ then
$(\ell + Bh)\,\iota = p\,\iota = 0 \ne 1$. $\square$

`a_bounded_value_zero_mod_p_is_zero` (line 31) is the general form: a bounded value that is zero
modulo $p$ is zero. The test `test/one_note.rs` (`a_dummy_worth_p_is_refused`) checks the
instance, and `a_dead_input_cannot_carry_value` checks the dead-bit forgery.
