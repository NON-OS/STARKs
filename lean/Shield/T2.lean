-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.T1

/-!
The summed soundness of the T2 transfer set, and the width its hash needs for it.

**T2**: rate 2^-9, 27 queries after a 24-bit query grind, 24-bit commit and
DEEP grinds, final degree 2^8 (one radix-8 fold), each grind one nonce
(format 8, `stark8::transcript_wide::Wide::grind`) and so credited in full
(`Shield.T1.Grind`).

**The rounds** (Johnson radius, BCIKS20, `stark_params::rounds`), over
`K = F_p^3`, `p = 2^64 - 2^32 + 1`, a 2^20 domain at rate `ρ = 2^-9`, the
proximity parameter `m = 5`, so `√ρ (1 + 1/(2m)) = 11 / (160 √2)`:

* query: `(11 / (160 √2))^n / 2^gq`, one draw of `n` positions (T2: 27), so at
  `n = 27` the term is `11^27 / (160^27 2^13 √2 2^gq)`;
* a line: `ε = (m + 1/2)^7 N^2 / (3 ρ^(3/2) |K|) = 11^7 2^46 √2 / (3 p^3)`;
* DEEP, two lines after its grind (z, and gz by `δ γ'`, `γ'` drawn apart): `2 ε / 2^gd`;
* the one radix-8 fold, a degree-7 curve: `7 ε / 2^gc`;
* composition, 301 constraints (49 transitions, 251 row rules, one
  boundary; `air8::shield`): `301 / p^3`; out of domain, the degree of
  the identity, `8 (2^11 - 1) + 61 + 1 = 16438` with its 61 random rows
  (`2q + 7`; `stark8::stark::domain`): `16438 / p^3`.

The bound holds for every `m ≥ 3`; `m = 5` is fixed here, before any proof
is drawn, and gives the largest sum; `stark_params` fixes the same `m = 5` and
prints 141.45. `√2` is bracketed as in
`Shield.T1`.

**The hash.** The rounds above treat Keccak as a random oracle. A Merkle
root or a transcript state is only as binding as the hash is collision
resistant, and a `b`-bit output gives way after about `2^(b/2)` calls
(birthday bound `t^2 / 2^b` for `t` calls). Keccak-256 alone caps a set at
128 bits; T2 hashes with `W(x) = K(x ‖ 0) ‖ K(x ‖ 1)[0..3]`, two oracle calls on
inputs that never coincide (their last bytes differ), so a 280-bit oracle,
and its transcript state is 280 bits too (`stark8::hash::wide`).
-/

namespace Shield.T2

set_option exponentiation.threshold 8000
set_option maxRecDepth 100000

/-- Goldilocks. -/
def p : Nat := 18446744069414584321

/-- T2 grinds, query, commit and DEEP: one nonce each. -/
def query : Shield.T1.Grind := ⟨24, 0⟩
def commit : Shield.T1.Grind := ⟨24, 0⟩
def deep : Shield.T1.Grind := ⟨24, 0⟩

/-- The rational bracket on √2. -/
def S : Nat := 10 ^ 7
def sLo : Nat := 14142135
def sHi : Nat := 14142136

theorem sqrt_two_bracket : sLo ^ 2 < 2 * S ^ 2 ∧ 2 * S ^ 2 < sHi ^ 2 := by decide

/-- The degree of the out-of-domain identity: `8 (n - 1)` and the 61 random
rows plus one (`the_constants_are_the_set` derives it). -/
def oodDegree : Nat := 16438

/-- The summed error at 27 queries and credits `q`, `c`, `d`, with `a / S` for `√2` in the
query term and `b / S` in the lines, as `num a b q c d / den a q c d`: the query term
`11^27 S / (160^27 2^(13 + q) a)`, the fold and DEEP
`(7 · 2^d + 2 · 2^c) 11^7 2^46 b / (S 3 p^3 2^(c + d))`, composition and out of domain
`3 (301 + 16438) / (3 p^3)`. -/
def den (a q c d : Nat) : Nat := 160 ^ 27 * 2 ^ (13 + q) * a * (S * 3 * p ^ 3 * 2 ^ (c + d))

def num (a b q c d : Nat) : Nat :=
  11 ^ 27 * S * (S * 3 * p ^ 3 * 2 ^ (c + d))
    + (7 * 2 ^ d + 2 * 2 ^ c) * 11 ^ 7 * 2 ^ 46 * b * (160 ^ 27 * 2 ^ (13 + q) * a)
    + 3 * (301 + oodDegree) * S * 2 ^ (c + d) * (160 ^ 27 * 2 ^ (13 + q) * a)

/-- The summed error from above (`√2` low in the query term, high in the lines) and from below. -/
def numUp : Nat := num sLo sHi query.credit commit.credit deep.credit
def denUp : Nat := den sLo query.credit commit.credit deep.credit
def numLo : Nat := num sHi sLo query.credit commit.credit deep.credit
def denLo : Nat := den sHi query.credit commit.credit deep.credit

theorem t2_grinds_count_in_full :
    query.credit = 24 ∧ commit.credit = 24 ∧ deep.credit = 24 := by decide

/-- **T2 clears 140 bits**: the summed error is below 2^-140. -/
theorem t2_clears_one_hundred_forty : numUp * 2 ^ 140 < denUp := by decide

/-- **And its figure is 141.4**: the error lies between 2^-141.5 and 2^-141.4,
stated on tenth powers so it stays in `Nat`. -/
theorem t2_summed_bits :
    numUp ^ 10 * 2 ^ 1414 < denUp ^ 10 ∧ denLo ^ 10 < numLo ^ 10 * 2 ^ 1415 := by decide

/-- **With the hash, 139.5 to 139.6 bits**: the rounds and the birthday term
of the 280-bit hash at one unit of work (`birthday`: `2^-140`), summed, lie
between 2^-139.6 and 2^-139.5. Of the two, the hash and the query round, the
hash is the larger. -/
theorem t2_with_the_hash :
    (numUp * 2 ^ 140 + denUp) ^ 10 * 2 ^ 1395 < (denUp * 2 ^ 140) ^ 10 ∧
      (denLo * 2 ^ 140) ^ 10 < (numLo * 2 ^ 140 + denLo) ^ 10 * 2 ^ 1396 := by decide

/-- The query round is the weakest: its term alone is above 2^-141.8. -/
theorem the_query_round_binds :
    (160 ^ 27 * 2 ^ 37 * sHi) ^ 10 < (11 ^ 27 * S) ^ 10 * 2 ^ 1418 := by
  decide

/-- The line rounds, the two lines of DEEP and the seven of the fold after their
24-bit grinds, are together below 2^-143. -/
theorem the_line_rounds : (9 * 11 ^ 7 * 2 ^ 46 * sHi) * 2 ^ 143 < S * 3 * p ^ 3 * 2 ^ 24 := by
  decide

/-- Without its query grind the set would fall below 140 bits: the grind
carries bits the queries alone do not. -/
theorem without_the_query_grind_it_would_not :
    den sHi 0 commit.credit deep.credit < num sHi sLo 0 commit.credit deep.credit * 2 ^ 140 := by
  decide

/-! **The hash width.** A collision among `t` calls to a `b`-bit oracle has
chance at most `t^2 / 2^b`, so its cost over its chance, `2^b / t`, is at
least `2^(b/2)` for every `t ≤ 2^(b/2)`: at `b = 280`, 140 bits. -/

/-- Bytes in a T2 digest and in its transcript state. -/
def digestBytes : Nat := 35
def stateBytes : Nat := 35

/-- 280 bits each: a collision costs `2^140` calls, as many as the rounds give. -/
theorem the_hash_is_as_wide_as_the_rounds :
    8 * digestBytes = 2 * 140 ∧ 8 * stateBytes = 2 * 140 := by decide

/-- Keccak-256 alone would not do: 256 bits give way at `2^128` calls. -/
theorem keccak_alone_caps_at_128 : 8 * 32 = 2 * 128 ∧ 128 < 140 := by decide

/-- The birthday term at `t ≤ 2^140` calls: `t · 2^140 ≤ 2^280`, so the chance
`t^2 / 2^280` is at most `t / 2^140`, cost over chance at least `2^140`. -/
theorem birthday (t : Nat) (h : t ≤ 2 ^ 140) : t * 2 ^ 140 ≤ 2 ^ (8 * digestBytes) := by
  have e : 2 ^ 140 * 2 ^ 140 = 2 ^ (8 * digestBytes) := (Nat.pow_add 2 140 140).symm
  exact e ▸ Nat.mul_le_mul_right _ h

/-! **The set itself**, named so the prover and every verifier can be held
to it (`t1lab/tests/lean_set.rs` requires these to equal `stark8::stark::T2`). -/

def logBlowup : Nat := 9
def queries : Nat := 27
def finalLog : Nat := 8
def logRows : Nat := 11
def maxDegree : Nat := 8
def logDomain : Nat := 20
def folds : Nat := 1
def proximity : Nat := 5
def transitions : Nat := 49
def rowRules : Nat := 251
def boundaries : Nat := 1

/-- Each constant of the summed error comes from the set: the domain is the
rows at the rate; `160 √2` is `2m · 2^(9/2)`, `(2m + 1) / 2m` the proximity
factor and `2^(9/2) = 16 √2` that of the rate; `2^13 √2` is `(√2)^27`; the line term
`2^46 √2` is `N^2 ρ^(-3/2) / 2^7`; out of domain is degree `8 (n - 1)` and the
`2q + 7` random rows and one;
composition counts every rule; and the one fold carries `7 ε`. -/
theorem the_constants_are_the_set :
    logDomain = logRows + logBlowup ∧
      logBlowup % 2 = 1 ∧ queries % 2 = 1 ∧
      2 * proximity * 2 ^ ((logBlowup - 1) / 2) = 160 ∧
      2 * proximity + 1 = 11 ∧
      queries / 2 = 13 ∧
      2 * logDomain + (3 * logBlowup - 1) / 2 - 7 = 46 ∧
      maxDegree * (2 ^ logRows - 1) + (2 * queries + 7) + 1 = oodDegree ∧
      transitions + rowRules + boundaries = 301 ∧
      logRows - 3 * folds = finalLog ∧
      7 * folds = 7 := by
  decide

end Shield.T2
