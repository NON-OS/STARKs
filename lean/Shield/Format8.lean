-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.T1

/-!
The summed soundness of the format 8 set at every trace length it admits, and
of the on-chain measurement set, written as `Shield.T1` writes T1.

**Format 8** (`spec/format8/params.txt`, `stark8::stark::FORMAT8`): rate 2^-3,
54 queries after a 20-bit query grind, 20-bit commit and DEEP grinds, final
degree below 2^3, each grind one nonce and so credited in full
(`Shield.T1.Grind`). An admitted AIR has `2^l` rows for `1 ≤ l ≤ 19`, degree at
most 16 and at most 1024 constraints; the domain is `N = 2^(l + 3)`.

**The rounds** (Johnson radius, BCIKS20, `stark_params::rounds`), over
`K = F_p^3`, `p = 2^64 - 2^32 + 1`, proximity `m = 64`, so
`√ρ (1 + 1/(2m)) = 129 / (256 √2)`:

* query: `(129 / (256 √2))^54 / 2^gq = 129^54 / 2^(459 + gq)`, the 54 even;
* a line: `ε = (m + 1/2)^7 N^2 / (3 ρ^(3/2) |K|) = 129^7 2^(2l + 3) √2 / (3 p^3)`;
* DEEP, two lines after its grind: each column draws `γ` at z and its own
  `γ'` at gz after `δ`, so `(γ, γ'', δγ')` is uniform on `K^(2w+k)` unless
  `δ = 0` and BCIKS20 Theorem 1.6 applies to the batch as stated, error
  `ε + 1/|K| ≤ 2ε` (`affine_term_within_a_line`): `2 ε / 2^gd`;
* each radix-8 fold, a degree-7 curve: `7 ε / 2^gc`, `folds l` of them;
* composition at the cap, 1024 constraints: `1024 / p^3`; out of domain,
  degree `16 · 2^l`: `2^(l + 4) / p^3`.

`√2` is bracketed as in `Shield.T1`; the bound above uses `sHi` in the lines.
-/

namespace Shield.Format8

set_option exponentiation.threshold 6000
set_option maxRecDepth 100000

/-- Goldilocks. -/
def p : Nat := 18446744069414584321

/-- Format 8 grinds, query, commit and DEEP: one nonce each. -/
def query : Shield.T1.Grind := ⟨20, 0⟩
def commit : Shield.T1.Grind := ⟨20, 0⟩
def deep : Shield.T1.Grind := ⟨20, 0⟩

/-- The rational bracket on √2. -/
def S : Nat := 10 ^ 7
def sLo : Nat := 14142135
def sHi : Nat := 14142136

/-- The set itself (`stark8/tests/format8.rs` and `stark_params/tests/format8.rs`
hold the Rust constants to the same file these mirror). -/
def logBlowup : Nat := 3
def queries : Nat := 54
def finalLog : Nat := 3
def maxLogRows : Nat := 19
def maxDegree : Nat := 16
def maxConstraints : Nat := 1024

/-- FRI folds at `2^l` rows, as `stark_params::Params::folds` counts them:
`⌈(l - 3) / 3⌉`, at most `⌊l / 3⌋`. -/
def folds (l : Nat) : Nat := min ((l - finalLog + 2) / 3) (l / 3)

/-- The summed error at `2^l` rows with `a / S` for `√2` in the lines, as
`num a l / den`: the query term `129^54 / 2^479`, DEEP and the folds
`(2 + 7 folds) 129^7 2^(2l + 3) a / (S 3 p^3 2^20)`, composition and out of
domain `3 (1024 + 2^(l + 4)) / (3 p^3)`. -/
def den : Nat := 2 ^ 479 * (S * 3 * p ^ 3 * 2 ^ 20)

def num (a l : Nat) : Nat :=
  129 ^ 54 * (S * 3 * p ^ 3 * 2 ^ 20)
    + (2 + 7 * folds l) * 129 ^ 7 * 2 ^ (2 * l + 3) * a * 2 ^ 479
    + 3 * (maxConstraints + 2 ^ (l + 4)) * S * 2 ^ 20 * 2 ^ 479

theorem grinds_count_in_full :
    query.credit = 20 ∧ commit.credit = 20 ∧ deep.credit = 20 := by decide

/-- The query exponent: `(256 √2)^54 = 2^(8 · 54 + 27)`, and the grind adds 20. -/
theorem the_query_constant : 8 * queries + queries / 2 + query.credit = 479 ∧ queries % 2 = 0 := by
  decide

/-- At the caps the domain is `2^22` and six folds reach degree below `2^3`. -/
theorem the_caps : maxLogRows + logBlowup = 22 ∧ folds maxLogRows = 6 := by decide

/-- **Every admitted trace length clears 100 bits**: at `2^l` rows,
`1 ≤ l ≤ 19`, the summed error is below 2^-100. -/
theorem format8_clears_one_hundred :
    ∀ l, l < maxLogRows + 1 → 1 ≤ l → num sHi l * 2 ^ 100 < den := by
  decide

/-- **At its caps the figure is 100.3**: the error at `2^19` rows lies between
2^-100.4 and 2^-100.3 (`√2` high in the lines above, low below), stated on
tenth powers so it stays in `Nat`. -/
theorem format8_summed_bits :
    num sHi maxLogRows ^ 10 * 2 ^ 1003 < den ^ 10 ∧
      den ^ 10 < num sLo maxLogRows ^ 10 * 2 ^ 1004 := by
  decide

/-- The query round is the weakest: its term alone is above 2^-100.4. -/
theorem the_query_round_binds : (2 ^ 479) ^ 10 < (129 ^ 54) ^ 10 * 2 ^ 1004 := by decide

/-- The term DEEP adds for drawing `γ'` apart, `1/|K|`, is within one line:
`3 ≤ 129^7 2^(2l + 3) √2` already at `l = 1`, so `ε + 1/|K| ≤ 2ε`. -/
theorem affine_term_within_a_line : 3 * S ≤ 129 ^ 7 * 2 ^ 5 * sLo := by decide

/-! **The on-chain measurement set** (`air8/src/bin/emit_evm8`,
`stark_params::points::EVM8_ATTEST`): the attestation AIR, `2^9` rows of degree
9 and 22 constraints, rate `2^-12` on a `2^21` domain, 13 queries after a
28-bit grind, 20-bit fold and DEEP grinds, two radix-8 folds, `m = 64`. With
`√ρ (1 + 1/(2m)) = 129 / 2^13` the query term is `129^13 / 2^(169 + 28)`; the
rate is even, so a line is `ε = 129^7 2^53 / (3 p^3)` with no `√2`. DEEP draws
`γ'` apart as format 8 does. -/

def evmDen : Nat := 2 ^ 197 * (3 * p ^ 3 * 2 ^ 20)

def evmNum : Nat :=
  129 ^ 13 * (3 * p ^ 3 * 2 ^ 20)
    + (2 + 7 * 2) * 129 ^ 7 * 2 ^ 53 * 2 ^ 197
    + 3 * (22 + 9 * 2 ^ 9) * 2 ^ 20 * 2 ^ 197

/-- **The measurement set clears 100 bits**: its summed error is below 2^-105. -/
theorem evm8_clears_one_hundred : evmNum * 2 ^ 105 < evmDen := by decide

/-- Its constants follow from the set: `2^13 = 2^(12/2) · 128`, thirteen
queries and the grind give `2^(13 · 13 + 28)`, and the `2^53` of the line is
`N^2 ρ^(-3/2) / 2^7` at `N = 2^21`. -/
theorem evm8_constants : 13 * 13 + 28 = 197 ∧ 2 * 21 + 3 * 12 / 2 - 7 = 53 := by decide

end Shield.Format8
