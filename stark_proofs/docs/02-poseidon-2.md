# 02. Poseidon, part 2 of 2

Continued from [02-poseidon.md](02-poseidon.md).

## 5. Functions built on the permutation, continued

**Domain tag.** For a 64-bit value $v$, $\mathrm{tag}(v) = (v, 0, 0, 0)$
(`stark_proofs/src/shield/key/domain.rs:23`). A tag fills the second operand of a compression,
so outputs of compressions with different tags come from different preimages.

| tag | value | ASCII | use |
|---|---|---|---|
| `SPEND_DOMAIN` | `0x5350_4E44` | SPND | spend key |
| `NULL_DOMAIN` | `0x4E55_4C4C` | NULL | nullifier key |
| `NOTE_DOMAIN` | `0x4E4F_5445` | NOTE | note commitment |
| `DEAD_DOMAIN` | `0x4445_4144` | DEAD | a dummy input's nullifier position |
| `IMT_LEAF_DOMAIN` | `0x494D_544C` | IMTL | indexed-tree leaf |

[03-keys-notes-nullifiers.md](03-keys-notes-nullifiers.md) uses these.

## 6. The preimage AIR

`Poseidon` also implements `Air` (line 230). The trace has $t = 8$ columns and $2^5$ rows, one
state per row, and the round constants ride in eight periodic columns, one per lane
(`periodic_columns`, line 251).

**Transition.** For the window $(x, x')$ of two consecutive rows and the periodic values $c$ of
the first,

```math
C_j(x, x', c) = x'_j - \Big(\sum_{k} M_{jk}\, x_k^7 + c_j\Big), \qquad 0 \le j < 8
```

(`transition_impl`, line 210). The constraint degree is 7 (line 243).

**Boundary.** The capacity lanes $4..7$ of row 0 are zero, and the rate lanes $0..3$ of the last
row equal the public digest (`boundary`, line 260).

**Split form.** `round_split_generic` (line 177) takes the squares $x^2$ and $x^4$ as witness
cells and returns the round with the S-box as $x^4 \cdot x^2 \cdot x$, plus the two constraints
$x^2 - x \cdot x$ and $x^4 - x^2 \cdot x^2$. Every constraint then has degree three. The
transcript regions (`transcript_check.rs`) and the membership regions
(`multi_membership/rules.rs`) of the recursion use this form (see 05-air.md).

All forms share `mds_rc` (line 195), so the native hash, the AIR and the recursion's regions
compute one function.

## 7. Security margin

The permutation targets $M = 128$ bits of security, set by the capacity: a sponge with
capacity $c = 256$ bits is indifferentiable from a random oracle up to $2^{c/2} = 2^{128}$ calls to the permutation, and the paper claims $2^M$ security against collisions and preimages [5, §5, §5.2]. The
attacks below are the ones the Poseidon paper uses to set round numbers. With $t = 8$,
$\alpha = 7$, $`\log_2 p \approx 64`$ and $M = 128$:

**Statistical attacks.** Differential and linear attacks can apply when
$`R_F < 6`$ for $`M \le (\lfloor \log_2 p \rfloor - C)(t + 1)`$, and when $`R_F < 10`$ otherwise,
where $`C = \log_2(\alpha - 1)`$ [5, §5.5.1, eq. (2)]. Here $`C = \log_2 6 \approx 2.58`$ and
$(63 - 2.58) \cdot 9 \approx 544 \ge 128$, so the threshold is 6 full rounds.

**Interpolation.** An $R$-round permutation can be attacked when

```math
R \le \lceil \log_\alpha(2) \cdot \min\{M, \log_2 p\} \rceil + \lceil \log_\alpha t \rceil
```

[5, §5.5.2, eq. (3)]. Here $`\lceil 64 / \log_2 7 \rceil + \lceil \log_7 8 \rceil = 23 + 2 = 25`$.

**Gröbner bases.** An attack faster than $2^M$ exists if any of

```math
R_F + R_P \le \log_\alpha(2)\min\{M, \log_2 p\}, \quad
R_F + R_P \le t - 1 + \log_\alpha(2)\min\Big\{\tfrac{M}{t+1}, \tfrac{\log_2 p}{2}\Big\}, \quad
(t - 1) R_F + R_P \le t - 2 + \frac{M}{2 \log_2 \alpha}
```

holds [5, §5.5.2, eq. (4)]. With $`R_P = 0`$ the three right-hand sides are $22.8$, $12.1$ and,
for the third, $`R_F \le 4.1`$.

| attack | largest round count it reaches | rounds here |
|---|---:|---:|
| statistical | 5 full rounds | 32 |
| interpolation | 25 | 32 |
| Gröbner, first bound | 22 | 32 |

The paper adds two full rounds and 7.5 percent of the partial rounds as a security margin
[5, §5.4]. The largest bound above plus two full rounds is 27, below 32.

**Open item 7.1.** This instance is not one of the published Poseidon instances. It differs in
four ways: all rounds are full, the constants come from BLAKE3 and not the Grain LFSR, the
linear layer is the Cauchy matrix of Section 3, and the constants follow the matrix. The bounds
above are the published round-number bounds evaluated at these parameters. No third-party
cryptanalysis of this instance exists.

## 8. Known answers

`the_permutation_vector` in `poseidon.rs` (line 322) prints $\pi(1, 2, \dots, 8)$, the hash of
$(1, 2, 3, 4)$, $`c_{0,0}`$ and $`M_{00}`$, and pins them in its assertion. The contract checks its
own known answers at construction. A second implementation reproduces these values before it
computes anything else.
