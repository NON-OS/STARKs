# 4. Zero knowledge

A proof reveals values and digests; both are masked (`stark8/src/stark/zk.rs`, `salt.rs`). The
randomness is a Keccak stream from the entropy of the prover, under separate domain tags for the
masks (`NONOS-STARK8-ZK`) and the salts (`NONOS-STARK8-SALT`).

```mermaid
flowchart LR
    E["entropy of the caller"] --> ZK["Keccak in counter mode<br/>NONOS-STARK8-ZK"]
    E --> SL["Keccak in counter mode<br/>NONOS-STARK8-SALT"]
    ZK --> RR["last |R| rows of every trace column<br/>uniform, read by no transition"]
    ZK --> RHO["ρ_j of degree at most q<br/>chunk j carries x^s ρ_j - ρ_(j-1)"]
    ZK --> G["G, uniform of degree below n<br/>committed beside the chunks"]
    SL --> SA["(s0, s1) uniform in F_p^2<br/>fresh a leaf of every tree"]
    RR --> V1["2q + 6 trace values a column:<br/>uniform once |R| at least 2q + 6 (Lemma U)"]
    RHO --> V2["q + 1 values a chunk:<br/>uniform but for the one sum checked"]
    G --> V3["every FRI opening: an opening of<br/>a uniform polynomial of degree below n"]
    SA --> V4["unopened leaf digests:<br/>uniform in the random-oracle model"]
```

## 4.1 Values

- **Trace.** Over F_p a column is revealed at the q query points, at the q points after them through
  the composition, and at z and gz, which lie in F_p^3: q + q + 3 + 3 = 2q + 6 values. The last |R|
  rows of every column are uniform and no transition reads them. Lemma U (per column, the random
  part is P(X) = Z_(H\R)(X) g(X), with g uniform of degree below |R|): for distinct base points
  x_1..x_s in L, and z, gz with c distinct minimal polynomials among them (c = 2 in general; c = 1
  when gz is a conjugate of z), the map g -> (P(x_1..x_s), P mod m_z, P mod m_gz) is onto F_p^s x
  K^c exactly when |R| >= s + 3c. Proof: CRT onto F_p[X]/(Π(X - x_i) m_z m_gz); Z_(H\R) is a unit
  modulo each factor, as no root lies in H (L is disjoint from H, and z and gz are off H and L: both
  sides draw z again until z^n ≠ 1 and (z/σ)^|L| ≠ 1 for σ the shift of L, `draw_z` at
  `stark8/src/stark/mod.rs:153-161`, and gz follows: g^n = 1 and |L| is a multiple of n, so z off H
  and L puts gz off them; a z in F_p only lowers the view). Columns are independent. With s = 2q and
  c = 2 the values are uniform once |R| >= 2q + 6. `stark8/tests/zk_rank.rs` measures the rank: 2q +
  6 of 2q + 6 at the T1 and T2 margin (52 of 52 at T1, 60 of 60 at T2 with 27 queries), 2q + 2 at the
  format 8 margin.
  Lemma U is machine checked in `lean/Shield/LemmaU` (`lemma_u_values`, on propext and
  Quot.sound alone), from the field laws through the CRT; `stark8/tests/lemma_u.rs` ties its
  bound to the T1 margin. The one step on paper is field theory: X^3 - 2 being irreducible, a z
  outside F_p has an irreducible cubic minimal polynomial with no root in F_p, two distinct
  ones are coprime, and Z_(H\R)(z) ≠ 0 makes Z_(H\R) invertible modulo m_z.
- **The margin.** T1 and T2 take |R| = 2q + 7 (`Params::zk_margin`, `zk::rows`): 2q + 6, and one row
  more so that leaves without salts need no change of row count. A statement has n - 2q - 8 rows:
  at T1 (2^11 rows, 23 queries), 1,994 of 2,048, of which the transfer uses 1,984 (62 blocks of
  32). Format 8 keeps 2q + 2 for its pinned statements: four values a column lie outside the
  masks, so a format 8 proof is not zero knowledge and must not carry a private witness. At
  2q + 2 on the T1 AIR, the composition and the uncovered values together fix no linear form of
  the witness (`t1lab/tests/zk_leak`); that bound is no part of the claim. The trace height
  counts the margin (`air8::shield::layout::log_rows_for`): at 2^11 rows and margin 7 the
  transfer fits up to 28 queries (`air8/tests/trace_height.rs`).
- **Composition.** H is cut at stride s = n - (q + 1); chunk j carries `x^s ρ_j - ρ_(j-1)` with ρ
  uniform of degree at most q. The masks cancel in `Σ_j x^(js) H'_j = H`, every chunk stays below
  degree n, and the q + 1 values a chunk reveals are uniform but for the one sum the verifier
  checks.
- **FRI.** A uniform G of degree below n is committed beside the chunks and added to the DEEP
  polynomial, so every FRI opening is an opening of a uniform polynomial of degree below n.

## 4.2 Digests

An authentication path reveals digests of leaves the proof does not open. Unsalted, a guessed
witness would fix the random rows and let those digests be recomputed offline. So every leaf of
every tree (trace, composition, each FRI layer) is `H(s0 ‖ s1 ‖ row)` with (s0, s1) uniform in
F_p^2, fresh a leaf and opened with it. In the random-oracle model an unopened salted leaf is a
uniform digest, independent of its row. The salts cost 16 bytes an opening.

## 4.3 Simulator

Draw every revealed value uniformly subject to the identities of the verifier, build FRI honestly
from a polynomial chosen to match, draw each unopened leaf digest uniformly, and program the oracle
at the opened leaves. `stark8/tests/stark.rs` checks that two proofs of one statement share no
digest, and `stark8/tests/zk.rs` that the masked chunks sum to H and fit below n.

```mermaid
flowchart TD
    A["draw every revealed value uniformly,<br/>subject to the identities of the verifier"] --> B["build FRI honestly from<br/>a polynomial chosen to match"]
    B --> C["draw each unopened leaf digest uniformly"]
    C --> D["program the oracle at the opened leaves"]
    D --> VIEW["the simulated view: values, digests, openings"]
    REAL["a real proof at 2q + 7 random rows (T1, T2)"] --> RVIEW["the real view"]
    VIEW -. "uniform in both: Lemma U for the trace,<br/>masks for chunks and FRI, salts for digests" .- RVIEW
    F8["format 8 at 2q + 2 rows:<br/>four values a column outside the masks,<br/>not zero knowledge"]
```

## 4.4 The entropy

The prover takes its entropy from the caller. The streams of the masks and salts are Keccak in
counter mode over a seed hashed from it; a caller may pass fresh randomness or the output of a PRF
keyed by a secret it alone holds. With a PRF, the proof stays zero knowledge up to the advantage of
the PRF while the key is secret, provided the input of the PRF covers the whole statement and
witness (two witnesses must never share a mask); equal inputs then give identical proofs, revealing
only their equality, and disclosure of the key unmasks every proof made under it.

The same holds for the entropy and what is drawn from it, so the prover leaves neither behind:
the wallet prover and the device API zero the entropy buffer the caller passed, and the prover
clears the seeds of the mask and salt streams, the salt messages, the masks and the hash states
that held the seeds when a proof is made or refused (`docs/09-constant-time.md`, section 9.2).
