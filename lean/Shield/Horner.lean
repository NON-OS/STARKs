-- NONOS Operating System (AGPL-3.0-or-later)
import Shield.Horner.Reduction
/-!
Horner evaluation of the final FRI polynomial, as the verifier runs it.

The final layer arrives as a coefficient list, lowest first, and the verifier
evaluates it once per query at that query's final point, reducing after every
multiply-add. Reducing once at the end gives the same value, and so does padding
the list with zero coefficients. The cost is one multiply-add per coefficient
per query, which is what moving the stop from 8 to 6 buys back.

Everything is `Nat`, core only.
-/

namespace Shield.Horner

/-! ## Where the reductions go -/

/-- Reducing after every step agrees with reducing once at the end. -/
theorem reducing_once_at_the_end_agrees (m x : Nat) (cs : List Nat) :
    eval m x cs = hornerN x cs % m := by
  induction cs with
  | nil => simp only [eval, hornerN, Nat.zero_mod]
  | cons c cs ih =>
    simp only [eval, hornerN]
    rw [ih, ← reducing_the_right_summand_first_is_free c (x * (hornerN x cs % m)) m,
      reducing_the_right_factor_first_is_free, reducing_the_right_summand_first_is_free]

theorem power_sum_is_horner (x : Nat) (cs : List Nat) :
    ∀ i, powerSum x i cs = x ^ i * hornerN x cs := by
  induction cs with
  | nil =>
    intro i
    simp only [powerSum, hornerN, Nat.mul_zero]
  | cons c cs ih =>
    intro i
    simp only [powerSum, hornerN]
    rw [ih (i + 1), Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm c]

/-- The verifier's loop computes the polynomial the prover committed to. -/
theorem horner_is_the_power_sum (m x : Nat) (cs : List Nat) :
    eval m x cs = powerSum x 0 cs % m := by
  rw [reducing_once_at_the_end_agrees, power_sum_is_horner, Nat.pow_zero, Nat.one_mul]

/-- The point may be reduced before the loop starts. -/
theorem the_point_can_be_reduced_first (m x : Nat) (cs : List Nat) :
    eval m (x % m) cs = eval m x cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [eval]
    rw [ih, ← reducing_the_right_summand_first_is_free c (x % m * eval m x cs) m,
      reducing_the_left_factor_first_is_free, reducing_the_right_summand_first_is_free]

/-- So may the constant coefficient. -/
theorem the_constant_can_be_reduced_first (m x c : Nat) (cs : List Nat) :
    eval m x ((c % m) :: cs) = eval m x (c :: cs) := by
  simp only [eval]
  exact reducing_the_left_summand_first_is_free c (x * eval m x cs) m

/-- Adding to the constant term adds to the value. -/
theorem the_constant_term_is_linear (m x a b : Nat) (cs : List Nat) :
    (eval m x (a :: cs) + b) % m = eval m x ((a + b) :: cs) := by
  simp only [eval]
  rw [reducing_the_left_summand_first_is_free]
  have e : a + x * eval m x cs + b = a + b + x * eval m x cs := by omega
  rw [e]

/-- At the point one the polynomial is the sum of its coefficients. -/
theorem at_one_it_is_the_sum (m : Nat) (cs : List Nat) : eval m 1 cs = sum cs % m := by
  induction cs with
  | nil => simp only [eval, sum, Nat.zero_mod]
  | cons c cs ih =>
    simp only [eval, sum, Nat.one_mul]
    rw [ih, reducing_the_right_summand_first_is_free]

/-! ## Concrete evaluations mod p -/

theorem eval_two_at_one_one_one : eval p 2 [1, 1, 1] = 7 := by decide

theorem eval_three_at_x_squared : eval p 3 [0, 0, 1] = 9 := by decide

/-- `1 + (p - 1)` is `p`, which is zero. -/
theorem eval_minus_one_at_one_one : eval p (p - 1) [1, 1] = 0 := by decide

theorem eval_seven_at_five_plus_x_cubed : eval p 7 [5, 0, 0, 1] = 348 := by decide

theorem eval_ten_reads_the_digits : eval p 10 [1, 2, 3] = 321 := by decide

theorem eval_three_at_two_seven_one_eight : eval p 3 [2, 7, 1, 8] = 248 := by decide

/-- `(p - 1) ^ 2` is one mod p. -/
theorem minus_one_squared_is_one : eval p (p - 1) [0, 0, 1] = 1 := by decide

theorem minus_one_is_minus_one : eval p (p - 1) [0, 1] = p - 1 := by decide

/-- A coefficient equal to p is a zero coefficient. -/
theorem a_coefficient_of_p_is_zero : eval p 5 [p, 1] = 5 := by decide

theorem the_sum_reduces : eval p 2 [p - 1, 1] = 1 := by decide

theorem padded_twice_is_unchanged : eval p 2 (pad [1, 1, 1] 2) = 7 := by decide

theorem the_power_sum_agrees_at_seven : powerSum 7 0 [5, 0, 0, 1] % p = 348 := by decide

theorem the_power_sum_agrees_at_three : powerSum 3 0 [2, 7, 1, 8] % p = 248 := by decide

theorem the_power_sum_agrees_at_minus_one : powerSum (p - 1) 0 [0, 0, 1] % p = 1 := by decide

theorem unreduced_horner_at_seven : hornerN 7 [5, 0, 0, 1] = 348 := by decide

theorem the_sum_at_one : eval p 1 [3, 4, 5] = 12 := by decide

/-! ## What the verifier pays -/

/-- FRI layers at a bound, a stop and a fold, at least one. -/
def layers (bound stop fold : Nat) : Nat := max 1 ((bound - stop) / fold)

/-- Coefficients of the final polynomial the layers leave. -/
def finalCoeffs (bound stop fold : Nat) : Nat := 2 ^ (bound - layers bound stop fold * fold)

/-- One evaluation per query at `coeffs` multiply-adds each. -/
def queryCost (coeffs queries : Nat) : Nat := coeffs * queries

def gas (perStep n : Nat) : Nat := perStep * n

/-- Memory words the loop allocates: `perStep` per multiply-add. -/
def wordsAllocated (perStep steps : Nat) : Nat := perStep * steps

/-- The shipped point: bound `2^21`, stop 8, fold 2, six layers, 512 coefficients. -/
theorem shipped_layers : layers 21 8 2 = 6 := by decide
theorem shipped_final_coeffs : finalCoeffs 21 8 2 = 512 := by decide

/-- A stop of 6 takes one more layer and leaves 128. -/
theorem stop_six_layers : layers 21 6 2 = 7 := by decide
theorem stop_six_final_coeffs : finalCoeffs 21 6 2 = 128 := by decide

theorem shipped_steps : queryCost (finalCoeffs 21 8 2) 12 = 6144 := by decide
theorem stop_six_steps : queryCost (finalCoeffs 21 6 2) 12 = 1536 := by decide
theorem the_stop_saves_steps : 6144 - 1536 = 4608 := by decide

theorem shipped_gas : gas 40 6144 = 245760 := by decide
theorem stop_six_gas : gas 40 1536 = 61440 := by decide
theorem the_stop_saves_gas : gas 40 6144 - gas 40 1536 = 184320 := by decide

theorem a_full_final_costs_its_length (cs : List Nat) (h : cs.length = 512) :
    queryCost (steps cs) 12 = 6144 := by
  simp only [queryCost, steps]
  omega

theorem gas_splits_over_steps (g a b : Nat) : gas g (a + b) = gas g a + gas g b := by
  simp only [gas, Nat.mul_add]

theorem padding_is_paid_per_query (cs : List Nat) (k q : Nat) :
    queryCost (steps (pad cs k)) q = queryCost (steps cs) q + k * q := by
  simp only [queryCost, padding_costs_a_step_per_zero, Nat.add_mul]

/-! ## The two on-chain loops

The allocating loop builds two two-word structs per multiply-add. The assembly
loop keeps both in registers and allocates nothing. -/

theorem the_allocating_loop_allocates : wordsAllocated 4 6144 = 24576 := by decide

theorem the_allocating_loop_in_bytes : wordsAllocated 4 6144 * 32 = 786432 := by decide

theorem the_allocating_loop_at_stop_six : wordsAllocated 4 1536 = 6144 := by decide

theorem the_assembly_loop_allocates_nothing : wordsAllocated 0 6144 = 0 := by decide

theorem nothing_per_step_is_nothing (n : Nat) : wordsAllocated 0 n = 0 := by
  simp only [wordsAllocated, Nat.zero_mul]

end Shield.Horner
