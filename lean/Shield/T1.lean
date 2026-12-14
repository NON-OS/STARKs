-- NONOS Operating System (AGPL-3.0-or-later)

/-!
The T1 transfer set's summed soundness, with each grind credited at what a
re-drawing prover actually pays.

**The grind rule.** A grind of `g` bits searched as `2^c` chained nonces, each
of `g - c` bits against the state with the previous one absorbed, does not
cost a prover `2^g` per fresh draw of the challenge after it: the prover keeps
the first `2^c - 1` nonces and searches only the last, `2^(g - c)` hashes for
each fresh state. Such a grind is credited at `g - c` bits. A single nonce
(`c = 0`) is credited at `g`. This is finding NKA-2026-016: format 7's launch
transcript chains its query grind in eight pieces (`GRIND_CHUNKS`), worth
`g - 3`. Format 8 (`stark8::transcript::Transcript::grind`) searches every grind as
one nonce, the query positions squeezed from the state with it absorbed, so
each of T1's grinds is credited in full.

**T1** (docs/03, section 3.5): rate 2^-7, 23 queries after a 20-bit query grind, 20-bit commit
and DEEP grinds, final degree 2^6.

**The rounds** (Johnson radius, BCIKS20, `stark_params::rounds`), over
`K = F_p^3`, `p = 2^64 - 2^32 + 1`, a 2^18 domain at rate `ρ = 2^-7`, the
proximity parameter `m = 64`, so `√ρ (1 + 1/(2m)) = 129 / (1024 √2)`:

* query: `(129 / (1024 √2))^n / 2^gq`, one draw of `n` positions (T1: 23), so at
  `n = 23` the term is `129^23 / (2^241 √2 2^gq)`;
* a line: `ε = (m + 1/2)^7 N^2 / (3 ρ^(3/2) |K|) = 129^7 2^39 √2 / (3 p^3)`;
* DEEP, two lines after its grind: each column draws `γ` at z and its own `γ'`
  at gz after `δ`, so `(γ, γ'', δγ')` is uniform on `K^(2w+k)` unless `δ = 0`
  and BCIKS20 Theorem 1.6 applies to the batch as stated, error
  `ε + 1/|K| ≤ 2ε` (`affine_term_within_a_line`, docs/03, section 3.4): `2 ε / 2^gd`;
* each of the 2 radix-8 folds, a degree-7 curve: `7 ε / 2^gc`;
* composition, 301 constraints (49 transitions, 251 row rules, one
  boundary; `air8::shield`): `301 / p^3`; out of domain, degree
  `8 * 2^11`: `2^14 / p^3`.

`√2` enters through the rate. It is bracketed by rationals, `sLo / S < √2 < sHi / S`, which the
kernel checks by squaring; the summed error is bounded above with `sLo` in the query term and
`sHi` in the lines, and below the other way round, each written over one denominator.
-/

namespace Shield.T1

-- The decided comparisons below raise 2 to exponents past the default
-- threshold; the kernel evaluates them exactly.
set_option exponentiation.threshold 6000
set_option maxRecDepth 100000

/-- A grind: its bits, and the log of how many chained nonces it is searched as. -/
structure Grind where
  bits : Nat
  logChunks : Nat
  deriving DecidableEq

/-- What a prover pays per fresh draw after it, in bits: the last nonce only. -/
def Grind.credit (g : Grind) : Nat := g.bits - g.logChunks

/-- Goldilocks. -/
def p : Nat := 18446744069414584321

/-- T1 grinds, query, commit and DEEP: one nonce each in format 8. -/
def query : Grind := ⟨20, 0⟩
def commit : Grind := ⟨20, 0⟩
def deep : Grind := ⟨20, 0⟩

/-- The rational bracket on √2. -/
def S : Nat := 10 ^ 7
def sLo : Nat := 14142135
def sHi : Nat := 14142136

theorem sqrt_two_bracket : sLo ^ 2 < 2 * S ^ 2 ∧ 2 * S ^ 2 < sHi ^ 2 := by decide

/-- The summed error at 23 queries and credits `q`, `c`, `d`, with `a / S` standing for `√2` in
the query term and `b / S` in the lines, as `num a b q c d / den a q c d`: the query term
`129^23 S / (2^(241 + q) a)`, the two folds and DEEP
`(14 · 2^d + 2 · 2^c) 129^7 2^39 b / (S 3 p^3 2^(c + d))`, composition and out of domain
`3 (301 + 2^14) / (3 p^3)`. -/
def den (a q c d : Nat) : Nat := 2 ^ (241 + q) * a * (S * 3 * p ^ 3 * 2 ^ (c + d))

def num (a b q c d : Nat) : Nat :=
  129 ^ 23 * S * (S * 3 * p ^ 3 * 2 ^ (c + d))
    + (14 * 2 ^ d + 2 * 2 ^ c) * 129 ^ 7 * 2 ^ 39 * b * (2 ^ (241 + q) * a)
    + 3 * (301 + 2 ^ 14) * S * 2 ^ (c + d) * (2 ^ (241 + q) * a)

/-- The summed error from above (`√2` low in the query term, high in the lines) and from below. -/
def numUp : Nat := num sLo sHi query.credit commit.credit deep.credit
def denUp : Nat := den sLo query.credit commit.credit deep.credit
def numLo : Nat := num sHi sLo query.credit commit.credit deep.credit
def denLo : Nat := den sHi query.credit commit.credit deep.credit

theorem t1_grinds_count_in_full :
    query.credit = 20 ∧ commit.credit = 20 ∧ deep.credit = 20 := by decide

/-- **T1 clears the floor**: the summed error is below 2^-100. -/
theorem t1_clears_one_hundred : numUp * 2 ^ 100 < denUp := by decide

/-- **And its figure is 100.2**: the error lies between 2^-100.3 and 2^-100.2,
stated on tenth powers so it stays in `Nat`. -/
theorem t1_summed_bits :
    numUp ^ 10 * 2 ^ 1002 < denUp ^ 10 ∧ denLo ^ 10 < numLo ^ 10 * 2 ^ 1003 := by decide

/-- The query round is the weakest: its term alone is above 2^-100.3. -/
theorem the_query_round_binds :
    (2 ^ 261 * sHi) ^ 10 < (129 ^ 23 * S) ^ 10 * 2 ^ 1003 := by
  decide

/-- Had T1 query grind been chained in eight pieces, as format 7 chains it, it would be
credited at 17 bits and the set would fall below the floor. -/
theorem chained_in_eight_it_would_not :
    (⟨20, 3⟩ : Grind).credit = 17 ∧
      den sHi 17 commit.credit deep.credit < num sHi sLo 17 commit.credit deep.credit * 2 ^ 100 := by
  decide

/-- The term DEEP adds for drawing `γ'` apart, `1/|K| = 1/p^3`, is within one
line `ε = 129^7 2^39 √2 / (3 p^3)`, so the paired batch is charged `2ε`. -/
theorem affine_term_within_a_line : 3 * S ≤ 129 ^ 7 * 2 ^ 39 * sLo := by decide

/-- DEEP round alone, two lines after 20 bits: above 124 bits (docs/03, section 3.4). -/
theorem delta_deep_round : (2 * 129 ^ 7 * 2 ^ 39 * sHi) * 2 ^ 124 < S * 3 * p ^ 3 * 2 ^ 20 := by
  decide

/-! **The set itself.** The parameters the bound above is written for, named
so that the prover and every verifier can be held to them:
`t1lab/tests/lean_set.rs` reads these definitions and requires them to equal
`stark8::stark::T1` and the shape of the T1 transfer (`air8::shield`). Lean is
the source of the set and of its proven bits; the verifiers carry it. -/

def logBlowup : Nat := 7
def queries : Nat := 23
def finalLog : Nat := 6
def logRows : Nat := 11
def maxDegree : Nat := 8
def logDomain : Nat := 18
def folds : Nat := 2
def transitions : Nat := 49
def rowRules : Nat := 251
def boundaries : Nat := 1

/-- Each constant of the summed error comes from the set: the domain is the
rows at the rate; `1024 √2` is `2^((7 - 1) / 2 + 7)` with the `√2` the odd rate
leaves; `2^241 √2` is `(1024 √2)^23`; the line term `2^39 √2` is
`N^2 ρ^(-3/2) / 2^7`; out of domain is degree `8 · 2^11`; composition counts
every rule; and the folds carry `7 ε` each. -/
theorem the_constants_are_the_set :
    logDomain = logRows + logBlowup ∧
      logBlowup % 2 = 1 ∧ queries % 2 = 1 ∧
      2 ^ ((logBlowup - 1) / 2 + 7) = 1024 ∧
      10 * queries + queries / 2 = 241 ∧
      2 * logDomain + (3 * logBlowup - 1) / 2 - 7 = 39 ∧
      maxDegree * 2 ^ logRows = 2 ^ 14 ∧
      transitions + rowRules + boundaries = 301 ∧
      7 * folds = 14 := by
  decide

end Shield.T1
