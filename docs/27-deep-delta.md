# 27. DEEP with one extra challenge: soundness note

Status: implemented in format 8 (`stark8::stark::deep`), every pinned format 8 proof re-emitted.
This note states the change and its soundness; the figures are decided in Lean
(`Shield.T1.delta_summed_bits`).

## 1. The change

Today the DEEP polynomial batches the trace quotients at z and at gz and the composition chunks'
quotients at z with 2W + K independent coefficients drawn from K = F_p^3 after the DEEP grind:

    f = sum_i gamma_i q_i^z + sum_i gamma'_i q_i^gz + sum_j gamma''_j h_j

The change draws W + K coefficients and one more element delta, and sets gamma'_i = delta gamma_i:

    f = A_gamma + delta B_gamma,
    A_gamma = sum_i gamma_i q_i^z + sum_j gamma''_j h_j,   B_gamma = sum_i gamma_i q_i^gz

A verifier then needs one weighted row sum per query, `sum_i gamma_i v_i`, in place of two: half the
row work of DEEP. The proof's bytes do not change.

## 2. Why it is sound

Write a(m, n, rho) = (m + 1/2)^7 n^2 / (3 rho^(3/2)) for BCIKS20's correlated-agreement threshold on
a line (Johnson radius). The theorem is a count: if more than a challenges z make u_0 + z u_1 close
to the code, then u_0 and u_1 agree with codewords on one common set of the radius's density. A
count holds for challenges drawn from any subset of the code's field, so drawing from F_p^3 keeps
the error at a / |F_p^3|, as the calculator already charges.

1. **delta, for a fixed gamma.** f is the line A_gamma + delta B_gamma. Unless A_gamma and
   B_gamma have correlated agreement, at most a values of delta make f close: error a / |K|.
2. **gamma.** The pair (A_gamma, B_gamma) is the gamma-combination of the pairs (q_i^z, q_i^gz)
   and (h_j, 0) in the 2-interleaved Reed-Solomon code. With K' = K[Y]/(Y^2 - r) for a
   non-residue r, a pair (u, v) is the word u + Y v over K', the interleaved code is the
   Reed-Solomon code over K' on the same domain, and a position agrees in the pair exactly when it
   agrees in K'. Coefficients from K lie in K', so the affine-space bound applies as before:
   unless every pair has correlated agreement, error a / |K|.
3. When both steps succeed, every q_i^z, q_i^gz and h_j agrees with a codeword on one common set,
   which is the conclusion the independent batch gave. The DEEP argument from there (claims at z
   and gz consistent with the committed trace) is unchanged.

So the DEEP round's error is two lines' instead of one, both after the same grind:

    eps_DEEP = 2 a / (|K| 2^g_DEEP)   in place of   a / (|K| 2^g_DEEP)

The added term is a / (|K| 2^g_DEEP) = 129^7 2^38 / (3 p^3 2^20) at T1, 2^-126.5. The proximity
gap bound itself is unchanged: the same threshold a, the same radius, the same field. Only the
number of times the DEEP round charges it moves, from one to two.

**Assumption D, named for review.** Step 2 and step 1 both use BCIKS20's correlated agreement
(their Theorem 1.6) as a count of bad challenges that holds for challenges from any subset of the
code's field: here F_p^3 inside K'. This is the first item of the audit scope's assumptions
([23-format8-audit.md](23-format8-audit.md) section 4) and is to be checked before anything else in
this note.

## 3. Figures at T1

At the set before the sweep (26 queries, a 24-bit query grind); T1 is now 25 queries at a 26-bit
query grind, 100.72 summed bits with delta (docs/29).

| | today | with delta |
|---|---:|---:|
| DEEP round | 126.5 bits | 125.5 bits |
| summed (Johnson radius, BCIKS20) | 101.708 | 101.708 |
| coefficients drawn | 110 | 60 |
| row multiply-adds a query | 6W = 306 | 3W = 153 |

The sum is bound by the query round, about 2^25 times the added term; both rows are decided
between 101.7 and 101.8 bits in `Shield.T1`.

## 4. What the change touches

stark8's prover and verifier (the DEEP draw and combination), nox_verify, the Python reference,
every Vyper and Yul verifier part that computes DEEP, the transcript's draw count, and every
pinned format 8 vector and proof, so a coordinated re-pin with shield-core.
