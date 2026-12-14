# 3. Soundness

What acceptance by a verifier proves. Every figure is a sum: the error of each round added, each
charged under the Johnson-radius proximity gaps of BCIKS20, with m = 64 at T1 and the format 8 set
and m = 5 at T2 (section 3.6). Lean and the tests named below
decide the arithmetic of the sum; that the bound applies rests on the assumptions of 3.4.

## 3.1 The rounds

Over K = F_p^3 on a domain of N points at rate ρ, with `ε = (m + 1/2)^7 N^2 / (3 ρ^(3/2) |K|)`,
the correlated-agreement error of BCIKS20 for a line (`stark_params::rounds`):

| round | error |
|---|---|
| composition | C / \|K\|, C the constraints and boundaries |
| out of domain | d · n / \|K\|, d the degree, n the rows |
| DEEP, two lines after its grind | 2 ε / 2^g_DEEP |
| each FRI fold, a degree-7 curve after its grind | 7 ε / 2^g_commit |
| queries | (√ρ (1 + 1/(2m)))^q / 2^g_query |

## 3.2 The T1 set

The transfer verified on chain (`spec/t1`, tree depth 26): 2^11 rows at rate 2^-7, a 2^18 domain, so
`√ρ (1 + 1/(2m)) = 129/(1024 √2)`; 23 queries, every grind 20 bits, two folds. Lean brackets `√2`
between 14142135/10^7 and 14142136/10^7 and bounds the sum from both sides.

| round | bits |
|---|---:|
| composition, 301 constraints | 183.8 |
| out of domain, degree 8 · 2^11 | 178.0 |
| DEEP, two lines after 20 bits | 124.0 |
| each of 2 folds after 20 bits | 122.2 |
| queries, (129/(1024 √2))^23 after 20 bits | 100.24 |
| **sum (Johnson radius, BCIKS20)** | **100.24** |

The figure of each round is `stark_params::Report` of these parameters; Lean decides the sum, the
DEEP round and the query round, with no axioms (`lean/Shield/T1.lean`):

| theorem | statement |
|---|---|
| `Shield.T1.t1_clears_one_hundred` | the summed error is below 2^-100 |
| `Shield.T1.t1_summed_bits` | it lies between 2^-100.3 and 2^-100.2 |
| `Shield.T1.the_query_round_binds` | the term of the query round alone is above 2^-100.3 |
| `Shield.T1.delta_deep_round` | the two DEEP lines after 20 bits: above 124 bits |
| `Shield.T1.affine_term_within_a_line` | 1/\|K\| ≤ ε, so the paired batch, ε + 1/\|K\|, is within its two lines |
| `Shield.T1.t1_grinds_count_in_full` | each grind is one nonce, credited at its bits |
| `Shield.T1.chained_in_eight_it_would_not` | a query grind chained in eight pieces would leave the set below 2^-100 |

`lake build Shield.T1 Shield.Audit` rebuilds them; `Shield.Audit` prints the axioms of each.

## 3.3 The format 8 set

The attestation and the rate 2^-3 transfer (`spec/format8/params.txt`), at its caps (2^22 domain,
degree 16, 1024 constraints): composition 182.0, out of domain 169.0, DEEP 122.0, each of six
folds 120.2, queries (54 after 20 bits) 100.4; summed **100.39**. `cargo run -p stark_params --bin
soundness` prints the rounds of every set. Lean decides the sum at every admitted trace length,
with the constraints and degree at their caps (`lean/Shield/Format8.lean`, no axioms):

| theorem | statement |
|---|---|
| `Shield.Format8.format8_clears_one_hundred` | at 2^l rows, 1 ≤ l ≤ 19, the summed error is below 2^-100 |
| `Shield.Format8.format8_summed_bits` | at the caps it lies between 2^-100.4 and 2^-100.3 |
| `Shield.Format8.the_query_round_binds` | the query round alone is above 2^-100.4 |
| `Shield.Format8.affine_term_within_a_line` | 1/\|K\| ≤ ε, so the paired DEEP batch is within its two lines |
| `Shield.Format8.evm8_clears_one_hundred` | the on-chain measurement set (`emit_evm8`, rate 2^-12, 13 queries after 28 bits) is below 2^-105 |

`t1lab/tests/lean_set.rs` holds `stark8::stark::FORMAT8` and its caps to the Lean definitions.

## 3.4 Assumptions

- **DEEP, no assumption beyond BCIKS20, at every set.** Format 8, T1 and T2 each draw a
  coefficient for each column at z (γ_c), one for each quotient chunk (γ''_j), δ, and a separate
  coefficient for each column at gz (γ'_c) (`Params::pair_gammas`), so
  D = Σ γ_c (t_c - t_c(z))/(x - z) + Σ γ''_j (H_j - H_j(z))/(x - z) + δ Σ γ'_c (t_c - t_c(gz))/(x - gz).
  Unless δ = 0, the vector (γ, γ'', δγ') is uniform over K^(2w+k), so D is a uniform point of the
  affine span of the quotients: BCIKS20 Theorem 1.6 applies as stated, error ε + 1/|K| ≤ 2ε
  (`affine_term_within_a_line` in `Shield.T1` and `Shield.Format8`). The round keeps its charge of
  2ε / 2^g, so no figure moved. The Python reference (`ref/stark.py`), the Yul and Vyper verifiers
  and the format 8 Solidity verifier draw the same coefficients (`spec/*/kat.txt`).
- **Assumption D, history; no set uses it.** Until 2026-12-14 T1 and format 8 reused γ_c at gz,
  and their DEEP round rested on the argument below, which is not a published theorem. It is kept
  as a record; no bit of any set rests on it. The
  correlated agreement of BCIKS20 for lines and affine spaces
  (their Theorem 1.6) is a count of bad challenges, so it holds for challenges drawn from any
  subset of the field of the code. f = A_γ + δ B_γ is a line in δ: unless A_γ and B_γ have
  correlated agreement, at most a values of δ make f close, error ε. The pair (A_γ, B_γ) is the
  γ-combination of the pairs (q_i^z, q_i^gz) and (h_j, 0) in the 2-interleaved Reed-Solomon code,
  which over K' = K[Y]/(Y^2 - r), r a non-residue, is the Reed-Solomon code on the same domain,
  agreeing position by position; coefficients from K lie in K', so the affine-space bound applies,
  error ε. When both hold, every quotient agrees with a codeword on one common set and the DEEP
  argument proceeds as with independent coefficients. So DEEP charges two lines, 2ε / 2^g. The
  ε of K' is not the ε of K (|K'| = |K|^2, the list size grows with the interleaving); the
  argument used only the count over K, a step that had no external check.
- Keccak-256 is a random oracle for Fiat-Shamir, the leaf salts and the grinds; a 25-byte
  digest binds while no collision is found, about 2^100 evaluations. At T2 each digest and the
  transcript state are W(x) = K(x ‖ 0x00) ‖ K(x ‖ 0x01)[0..3]: the two inputs differ in their
  last byte, so under the same model W is a random oracle with 280-bit output, and a collision
  takes about 2^140 evaluations (section 3.6).
- Proximity gaps up to the Johnson radius (BCIKS20), with m = 64 at T1 and format 8, m = 5 at T2. The capacity heuristic that
  `stark_params` prints beside each sum assumes the up-to-capacity conjecture, which is disproved
  (ePrint 2025/2046, 2026/782); it is not a security level.
- A grind credits its bits against a prover who re-draws after it. Every format 8 grind is one
  nonce with the draw squeezed from the state that absorbed it, so a fresh draw costs 2^g; a grind
  searched as 2^c chained nonces would be credited at g - c (`Shield.T1.Grind.credit`).

How the summed bound of sections 3.2 and 3.6 is put together, each round with its bits at T1 and
T2 and the assumptions it rests on; every one is a published bound:

```mermaid
flowchart TD
    COMP["composition, C / |K|<br/>301 constraints<br/>T1 183.8 bits, T2 183.8 bits"]
    OOD["out of domain, degree / |K|<br/>d (n - 1) + zk rows + 1<br/>T1 178.0 bits, T2 178.0 bits"]
    DEEP["DEEP, 2 ε / 2^g_DEEP<br/>T1 124.0 bits after 20, T2 145.9 bits after 24"]
    FOLD["each FRI fold, 7 ε / 2^g_commit<br/>T1 two folds of 122.2 bits after 20<br/>T2 one fold of 144.1 bits after 24"]
    QRY["queries, (√ρ (1 + 1/(2m)))^q / 2^g_query<br/>T1 (129/(1024 √2))^23, 100.24 bits after 20<br/>T2 (11/(160 √2))^27, 141.8 bits after 24"]
    SUM["summed error, Johnson radius, BCIKS20<br/>T1 100.24 bits, T2 141.4 bits"]
    COMP --> SUM
    OOD --> SUM
    DEEP --> SUM
    FOLD --> SUM
    QRY --> SUM
    AD["DEEP as one affine space, every set<br/>γ at z, δ, γ' at gz drawn apart<br/>BCIKS20 Theorem 1.6 as stated, ε + 1/|K| ≤ 2ε"]
    AJ["proximity gaps up to the Johnson radius<br/>BCIKS20, m = 64 at T1, m = 5 at T2"]
    AG["a grind is one nonce,<br/>credited at its bits"]
    AH["Keccak-256 as a random oracle;<br/>at T2 W, 280 bits, a collision about 2^140"]
    AD -.-> DEEP
    AJ -.-> DEEP
    AJ -.-> FOLD
    AJ -.-> QRY
    AG -.-> DEEP
    AG -.-> FOLD
    AG -.-> QRY
    AH -.-> SUM
    LEAN["Lean, no axioms in the sum theorems<br/>Shield.T1.t1_summed_bits<br/>Shield.T2.t2_summed_bits<br/>Shield.Format8.format8_clears_one_hundred"]
    SUM --- LEAN
```

Row constraints add no term: C counts them with the transitions, a quotient by Z_S(x) is a
polynomial exactly when the constraint vanishes on S, and z is drawn off the trace domain so
Z_S(z) ≠ 0.

**The note layer is the floor, at 128 bits.** Every figure above is the soundness of the proof:
the chance that a false statement passes. The notes themselves are held by Poseidon2 over
Goldilocks (width 8, x^7, 8 full and 22 partial rounds, the Plonky3 reference parameters), whose
commitments, nullifiers and tree nodes are four limbs, about 256 bits. Two notes with the same
commitment, or two inputs with the same nullifier, cost about 2^128 by the birthday bound
([02-statements.md](02-statements.md)). That is the security of the whole system: 128 bits, set
by the note layer and not by the proof. This level assumes the published security of Poseidon2;
its round numbers were not derived again here.

## 3.5 Why the T1 set

Every rate from 2^-3 to 2^-8, query grind from 20 to 32 bits, final degree 2^3 and 2^6 and digest
of 25 or 32 bytes was proved and measured at the fewest queries that give 100 summed bits
(`python3 t1lab/sweep.py target/release`, `t1_row`). Lower rates take fewer queries; final degree
2^6 removes a tree; 25-byte digests save 5.8 to 11.3 kB; no Merkle cap height pays, since the
multiproof already shares the top levels. Rate 2^-7 at 23 queries is 10.7% smaller than 2^-6 at 27
with the extensions at 410 MB; 2^-8 at 21 saves 1.3 kB more for twice the memory and time. The
query grind trades queries against the tail of the prover: a grind of g bits has a geometric
least nonce of mean 2^g, so its 99th percentile is about 4.6 times its mean, and T1 keeps 20 bits
so that one core without AVX-512 stays well within 10 s ([07-prover.md](07-prover.md) section 7.3).

## 3.6 The T2 set

The transfer at 140 bits (`spec/t2`, `stark8::stark::T2`): 2^11 rows at rate 2^-9, a 2^20 domain,
27 queries, every grind 24 bits, one fold to a last layer of degree below 2^8. At proximity
`m = 5`, `√ρ (1 + 1/(2m)) = 11/(160 √2)`; BCIKS20 holds for every fixed `m ≥ 3`, and 5 gives the
largest sum; `stark_params` fixes the same `m = 5` and prints 141.45.

| round | bits |
|---|---:|
| composition, 301 constraints | 183.8 |
| out of domain, degree 8 (2^11 - 1) + 61 + 1 = 16,438 | 178.0 |
| DEEP, two lines after 24 bits | 145.9 |
| the fold, a degree-7 curve after 24 bits | 144.1 |
| queries, (11/(160 √2))^27 after 24 bits | 141.8 |
| **sum (Johnson radius, BCIKS20)** | **141.4** |

A digest of 280 bits binds while no collision is found, about 2^140 calls. Added to the rounds as
a chance of `2^-140` per unit of work, the set gives between 139.5 and 139.6 bits
(`Shield.T2.t2_with_the_hash`). The figure 141.4 is the sum of the protocol rounds alone.

The out-of-domain identity has degree `d (n - 1) + zk_rows + 1`: at T2, 16,438 with its 61
random rows (`stark8::stark::domain`), the degree `Shield.T2` uses. `stark_params` charges
`d · n`, 16,384; the difference is 0.005 bits in a round 36 bits above the binding one, so no
printed figure moves.

A Merkle root or a transcript state binds only while the hash has no collision, about `2^(b/2)`
calls for `b` output bits, so Keccak-256 caps any set at 128 bits. T2 hashes with
`W(x) = K(x ‖ 0x00) ‖ K(x ‖ 0x01)[0..3]`, 280 bits from two Keccak-256 calls whose inputs never
coincide (their last bytes differ), for leaves, nodes and the transcript state
(`stark8::hash::wide`, `stark8::transcript_wide`); squeezes and grinds end in 0x02 and 0x03.
Lean decides (`lean/Shield/T2.lean`; the sum theorems use no axiom, `birthday` uses only
propext, as `lean/Shield/Audit.lean` prints and `ci/check_axioms.py` holds):

| theorem | statement |
|---|---|
| `Shield.T2.t2_clears_one_hundred_forty` | the summed error is below 2^-140 |
| `Shield.T2.t2_summed_bits` | it lies between 2^-141.5 and 2^-141.4 |
| `Shield.T2.the_query_round_binds` | the query round alone is above 2^-141.8 |
| `Shield.T2.the_line_rounds` | DEEP and the fold together, after 24 bits: below 2^-143 |
| `Shield.T2.without_the_query_grind_it_would_not` | without its query grind the set is below 2^-140 |
| `Shield.T2.the_hash_is_as_wide_as_the_rounds` | digest and state are 280 bits, twice 140 |
| `Shield.T2.keccak_alone_caps_at_128` | 256 bits give way at 2^128 calls |
| `Shield.T2.birthday` | for t ≤ 2^140 calls, t · 2^140 ≤ 2^280 |
| `Shield.T2.the_constants_are_the_set` | every constant above follows from the set |

`t1lab/tests/lean_set.rs` holds `stark8::stark::T2`, the shape of the transfer and the Keccak35 width
to the Lean definitions. `target/release/redteam_t2` flips every bit of the pinned proof through
the full verifier.
