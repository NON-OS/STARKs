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

**T1** (docs/29): 25 queries after a 26-bit query grind, 20-bit commit and
DEEP grinds, final degree 2^6.

**The rounds** (Johnson radius, BCIKS20, `stark_params::rounds`), over
`K = F_p^3`, `p = 2^64 - 2^32 + 1`, a 2^18 domain at rate `ρ = 2^-6`, the
proximity parameter `m = 64`, so `√ρ (1 + 1/(2m)) = 129 / 1024` exactly:

* query: `(129 / 1024)^n / 2^gq`, one draw of `n` positions (T1: 25);
* a line: `ε = (m + 1/2)^7 N^2 / (3 ρ^(3/2) |K|) = 129^7 2^38 / (3 p^3)`;
* DEEP, two lines after its grind (z, and gz by `δ γ`, docs/27): `2 ε / 2^gd`;
* each of the 2 radix-8 folds, a degree-7 curve: `7 ε / 2^gc`;
* composition, 264 constraints: `264 / p^3`; out of domain, degree
  `8 * 2^12`: `2^15 / p^3`.

The summed error is their sum, written over one denominator below.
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

/-- T1's grinds, query, commit and DEEP: one nonce each in format 8. -/
def query : Grind := ⟨26, 0⟩
def commit : Grind := ⟨20, 0⟩
def deep : Grind := ⟨20, 0⟩

/-- The summed error's denominator at `n` queries and credits `q`, `c`, `d`. -/
def den (n q c d : Nat) : Nat := 3 * p ^ 3 * 2 ^ (10 * n + q + c + d)

/-- Its numerator: query, two folds, DEEP's two lines, composition, out of domain. -/
def num (n q c d : Nat) : Nat :=
  129 ^ n * (3 * p ^ 3) * 2 ^ (c + d)
    + 14 * 129 ^ 7 * 2 ^ 38 * 2 ^ (10 * n + q + d)
    + 2 * 129 ^ 7 * 2 ^ 38 * 2 ^ (10 * n + q + c)
    + 3 * (264 + 2 ^ 15) * 2 ^ (10 * n + q + c + d)

/-- T1 as it ships: 25 queries, every grind one nonce. -/
def numT1 : Nat := num 25 query.credit commit.credit deep.credit
def denT1 : Nat := den 25 query.credit commit.credit deep.credit

theorem t1_grinds_count_in_full :
    query.credit = 26 ∧ commit.credit = 20 ∧ deep.credit = 20 := by decide

/-- **T1 clears the floor**: the summed error is below 2^-100. -/
theorem t1_clears_one_hundred : numT1 * 2 ^ 100 < denT1 := by decide

/-- **And its figure is 100.7**: the error lies between 2^-100.8 and 2^-100.7,
stated on tenth powers so it stays in `Nat`. -/
theorem t1_summed_bits :
    numT1 ^ 10 * 2 ^ 1007 < denT1 ^ 10 ∧ denT1 ^ 10 < numT1 ^ 10 * 2 ^ 1008 := by decide

/-- The query round is the weakest: its term alone is above 2^-100.8. -/
theorem the_query_round_binds :
    (3 * p ^ 3 * 2 ^ 250 * 2 ^ 26) ^ 10 < (129 ^ 25 * (3 * p ^ 3)) ^ 10 * 2 ^ 1008 := by
  decide

/-- Had T1's query grind been chained in eight pieces, as format 7's is, it
would be credited at 23 bits and the set would fall below the floor. -/
theorem chained_in_eight_it_would_not :
    (⟨26, 3⟩ : Grind).credit = 23 ∧
      den 25 23 commit.credit deep.credit < num 25 23 commit.credit deep.credit * 2 ^ 100 := by
  decide

/-- DEEP's round alone, two lines after 20 bits: above 125 bits (docs/27). -/
theorem delta_deep_round : (2 * 129 ^ 7 * 2 ^ 38) * 2 ^ 125 < 3 * p ^ 3 * 2 ^ 20 := by decide

/-! ### History

The set before the sweep (docs/29): 26 queries after a 24-bit query grind,
its other rounds as T1's. 101.7 summed bits; it is no longer pinned. -/

theorem pre_sweep_summed_bits :
    num 26 24 20 20 ^ 10 * 2 ^ 1017 < den 26 24 20 20 ^ 10 ∧
      den 26 24 20 20 ^ 10 < num 26 24 20 20 ^ 10 * 2 ^ 1018 := by decide

end Shield.T1
