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

**The rounds** (Johnson radius, BCIKS20, `stark_params::rounds`), over
`K = F_p^3`, `p = 2^64 - 2^32 + 1`, a 2^18 domain at rate `ρ = 2^-6`, the
proximity parameter `m = 64`, so `√ρ (1 + 1/(2m)) = 129 / 1024` exactly:

* query: `(129 / 1024)^26 / 2^gq`, one draw of 26 positions;
* a line: `ε = (m + 1/2)^7 N^2 / (3 ρ^(3/2) |K|) = 129^7 2^38 / (3 p^3)`;
* DEEP, one line after its grind: `ε / 2^gd`;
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

/-- The set's grinds, query, commit and DEEP: one nonce each in format 8. -/
def query : Grind := ⟨24, 0⟩
def commit : Grind := ⟨20, 0⟩
def deep : Grind := ⟨20, 0⟩

/-- The summed error's denominator, at credits `q`, `c`, `d`. -/
def den (q c d : Nat) : Nat := 3 * p ^ 3 * 2 ^ (260 + q + c + d)

/-- Its numerator: query, two folds, DEEP, composition and out of domain. -/
def num (q c d : Nat) : Nat :=
  129 ^ 26 * (3 * p ^ 3) * 2 ^ (c + d)
    + 14 * 129 ^ 7 * 2 ^ 38 * 2 ^ (260 + q + d)
    + 129 ^ 7 * 2 ^ 38 * 2 ^ (260 + q + c)
    + 3 * (264 + 2 ^ 15) * 2 ^ (260 + q + c + d)

/-- T1 as it ships: every grind one nonce. -/
def numT1 : Nat := num query.credit commit.credit deep.credit
def denT1 : Nat := den query.credit commit.credit deep.credit

theorem t1_grinds_count_in_full :
    query.credit = 24 ∧ commit.credit = 20 ∧ deep.credit = 20 := by decide

/-- **T1 clears the floor**: the summed error is below 2^-100. -/
theorem t1_clears_one_hundred : numT1 * 2 ^ 100 < denT1 := by decide

/-- **And its figure is 101.7**: the error lies between 2^-101.8 and 2^-101.7,
stated on tenth powers so it stays in `Nat`. -/
theorem t1_summed_bits :
    numT1 ^ 10 * 2 ^ 1017 < denT1 ^ 10 ∧ denT1 ^ 10 < numT1 ^ 10 * 2 ^ 1018 := by decide

/-- The query round is the weakest: its term alone is above 2^-101.8. -/
theorem the_query_round_binds :
    (3 * p ^ 3 * 2 ^ 260 * 2 ^ 24) ^ 10 < (129 ^ 26 * (3 * p ^ 3)) ^ 10 * 2 ^ 1018 := by
  decide

/-- Had T1's query grind been chained in eight pieces, as format 7's is, it
would be credited at 21 bits and the set would fall below the floor. -/
theorem chained_in_eight_it_would_not :
    (⟨24, 3⟩ : Grind).credit = 21 ∧
      den 21 commit.credit deep.credit < num 21 commit.credit deep.credit * 2 ^ 100 := by
  decide

/-! ### DEEP with one extra challenge (docs/27)

Coefficients `γ_i` at z and `δ γ_i` at gz in place of independent ones: the
DEEP round charges two lines after its grind instead of one, the same
threshold each. Its error gains one term equal to today's DEEP term. -/

/-- The numerator with that second DEEP line. -/
def numDelta : Nat := numT1 + 129 ^ 7 * 2 ^ 38 * 2 ^ (260 + query.credit + commit.credit)

/-- The DEEP round alone, two lines after 20 bits: still above 125 bits. -/
theorem delta_deep_round : (2 * 129 ^ 7 * 2 ^ 38) * 2 ^ 125 < 3 * p ^ 3 * 2 ^ 20 := by decide

/-- **With delta T1 stays at 101.7**, the query round still binding. -/
theorem delta_summed_bits :
    numDelta ^ 10 * 2 ^ 1017 < denT1 ^ 10 ∧ denT1 ^ 10 < numDelta ^ 10 * 2 ^ 1018 := by decide

/-! ### The sweep's candidate (docs/29)

The same rounds at any query count `n`: the query term is `(129/1024)^n`, so
the denominator's power of two is `10 n` in place of `10 · 26`. The
candidate draws 25 positions after a 26-bit query grind, its other grinds
and rounds as T1's, DEEP with its second line. -/

/-- The summed error's denominator at `n` queries. -/
def denN (n q c d : Nat) : Nat := 3 * p ^ 3 * 2 ^ (10 * n + q + c + d)

/-- Its numerator: query, two folds, DEEP's two lines, composition, out of domain. -/
def numN (n q c d : Nat) : Nat :=
  129 ^ n * (3 * p ^ 3) * 2 ^ (c + d)
    + 14 * 129 ^ 7 * 2 ^ 38 * 2 ^ (10 * n + q + d)
    + 2 * 129 ^ 7 * 2 ^ 38 * 2 ^ (10 * n + q + c)
    + 3 * (264 + 2 ^ 15) * 2 ^ (10 * n + q + c + d)

/-- At 26 queries the general form is T1's, DEEP's second line included. -/
theorem numN_at_t1 : numN 26 query.credit commit.credit deep.credit = numDelta ∧
    denN 26 query.credit commit.credit deep.credit = denT1 := by decide

/-- The candidate's query grind: one nonce of 26 bits. -/
def query26 : Grind := ⟨26, 0⟩

def numC : Nat := numN 25 query26.credit commit.credit deep.credit
def denC : Nat := denN 25 query26.credit commit.credit deep.credit

/-- **The candidate clears the floor**: below 2^-100. -/
theorem candidate_clears_one_hundred : numC * 2 ^ 100 < denC := by decide

/-- **Its figure is 100.7**: between 2^-100.8 and 2^-100.7. -/
theorem candidate_summed_bits :
    numC ^ 10 * 2 ^ 1007 < denC ^ 10 ∧ denC ^ 10 < numC ^ 10 * 2 ^ 1008 := by decide

end Shield.T1
