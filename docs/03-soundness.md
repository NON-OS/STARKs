# 3. Soundness

What a verifier's acceptance proves. Every figure is a sum: each round's error added, each charged
under the Johnson-radius proximity gaps of BCIKS20 with m = 64, and each is decided by the Lean
theorem or the test named beside it.

## 3.1 The rounds

Over K = F_p^3 on a domain of N points at rate ρ, with `ε = (m + 1/2)^7 N^2 / (3 ρ^(3/2) |K|)`,
BCIKS20's correlated-agreement error for a line (`stark_params::rounds`):

| round | error |
|---|---|
| composition | C / \|K\|, C the constraints and boundaries |
| out of domain | d · n / \|K\|, d the degree, n the rows |
| DEEP, two lines after its grind | 2 ε / 2^g_DEEP |
| each FRI fold, a degree-7 curve after its grind | 7 ε / 2^g_commit |
| queries | (√ρ (1 + 1/(2m)))^q / 2^g_query |

## 3.2 The T1 set

The transfer verified on chain (`spec/t1`): 2^12 rows at rate 2^-6, a 2^18 domain, so
`√ρ (1 + 1/(2m)) = 129/1024` exactly; 27 queries, every grind 20 bits, two folds.

| round | bits |
|---|---:|
| composition, 295 constraints | 183.8 |
| out of domain, degree 8 · 2^12 | 177.0 |
| DEEP, two lines after 20 bits | 125.5 |
| each of 2 folds after 20 bits | 123.7 |
| queries, (129/1024)^27 after 20 bits | 100.70 |
| **sum (Johnson radius, BCIKS20)** | **100.69** |

Lean decides it with no axioms (`lean/Shield/T1.lean`):

| theorem | statement |
|---|---|
| `Shield.T1.t1_clears_one_hundred` | the summed error is below 2^-100 |
| `Shield.T1.t1_summed_bits` | it lies between 2^-100.7 and 2^-100.6 |
| `Shield.T1.the_query_round_binds` | the query round's term alone is above 2^-100.8 |
| `Shield.T1.delta_deep_round` | DEEP's two lines after 20 bits: above 125 bits |
| `Shield.T1.t1_grinds_count_in_full` | each grind is one nonce, credited at its bits |
| `Shield.T1.chained_in_eight_it_would_not` | a query grind chained in eight pieces would leave the set below 2^-100 |

`lake build Shield.T1 Shield.Audit` rebuilds them; `Shield.Audit` prints each one's axioms.

## 3.3 The format 8 set

The attestation and the rate 2^-3 transfer (`spec/format8/params.txt`), at its caps (2^22 domain,
degree 16, 1024 constraints): composition 182.0, out of domain 169.0, DEEP 122.0, each of six
folds 120.2, queries (54 after 20 bits) 100.4; summed **100.39**. Every admitted trace length
clears 100 summed bits (`stark_params/tests/format8.rs`). `cargo run -p stark_params --bin
soundness` prints every set's rounds.

## 3.4 Assumptions

- **D, DEEP with δ** (check first). BCIKS20's correlated agreement for lines and affine spaces
  (their Theorem 1.6) is a count of bad challenges, so it holds for challenges drawn from any
  subset of the code's field. f = A_γ + δ B_γ is a line in δ: unless A_γ and B_γ have correlated
  agreement, at most a values of δ make f close, error ε. The pair (A_γ, B_γ) is the
  γ-combination of the pairs (q_i^z, q_i^gz) and (h_j, 0) in the 2-interleaved Reed-Solomon code,
  which over K' = K[Y]/(Y^2 - r), r a non-residue, is the Reed-Solomon code on the same domain,
  agreeing position by position; coefficients from K lie in K', so the affine-space bound applies,
  error ε. When both hold, every quotient agrees with a codeword on one common set and the DEEP
  argument proceeds as with independent coefficients. So DEEP charges two lines, 2ε / 2^g.
- Keccak-256 is a random oracle for Fiat-Shamir, the leaf salts and the grinds; a 25-byte
  digest binds while no collision is found, about 2^100 evaluations.
- Proximity gaps up to the Johnson radius (BCIKS20) with m = 64. The capacity heuristic that
  `stark_params` prints beside each sum assumes the up-to-capacity conjecture, which is disproved
  (ePrint 2025/2046, 2026/782); it is not a security level.
- A grind credits its bits against a prover who re-draws after it. Every format 8 grind is one
  nonce with the draw squeezed from the state that absorbed it, so a fresh draw costs 2^g; a grind
  searched as 2^c chained nonces would be credited at g - c (`Shield.T1.Grind.credit`).

Row constraints add no term: C counts them with the transitions, a quotient by Z_S(x) is a
polynomial exactly when the constraint vanishes on S, and z is drawn off the trace domain so
Z_S(z) ≠ 0.

## 3.5 Why the T1 set

Every rate from 2^-3 to 2^-6, query grind from 20 to 32 bits, final degree 2^3 and 2^6 and digest
of 25 or 32 bytes was proved and measured at the fewest queries that give 100 summed bits
(`python3 t1lab/sweep.py target/release`). Lower rates take fewer queries; final degree 2^6 removes
a tree; 25-byte digests save 5.8 to 11.3 kB; no Merkle cap height pays, since the multiproof
already shares the top levels. The query grind then trades queries against the prover's tail:
a grind of g bits has a geometric least nonce of mean 2^g, so its 99th percentile is about 4.6
times its mean. T1 is the cheapest point whose 99th percentile on one core stays within 10 s
without AVX-512 ([07-prover.md](07-prover.md) section 7.3): a 22-bit grind needs the same 27
queries, and a 24-bit one saves a query but takes 7.7 s with AVX-512 and past 10 s on AVX2 alone.
