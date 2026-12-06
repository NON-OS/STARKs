-- NONOS Operating System (AGPL-3.0-or-later)


/-! The first sections of `Shield.Horner`, which imports this file: reduction lemmas, from `Nat.add_mod` and `Nat.mul_mod`; small lists; the result is a residue; zero coefficients on top. -/

namespace Shield.Horner

/-- Horner's rule mod `m`, coefficients lowest first. -/
def eval (m x : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (c + x * eval m x cs) % m

/-- The same rule with no reduction at all. -/
def hornerN (x : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => c + x * hornerN x cs

/-- The textbook form: coefficient `i` times `x ^ i`, summed, starting at power `i`. -/
def powerSum (x : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | i, c :: cs => c * x ^ i + powerSum x (i + 1) cs

def sum : List Nat → Nat
  | [] => 0
  | c :: cs => c + sum cs

/-- Multiply-adds the verifier pays for one evaluation. -/
def steps (cs : List Nat) : Nat := cs.length

/-- A list of `k` coefficients claims a degree below `k`. -/
def degreeBound (cs : List Nat) : Nat := cs.length

/-- The list with `k` zero coefficients appended on top. -/
def pad (cs : List Nat) : Nat → List Nat
  | 0 => cs
  | k + 1 => pad cs k ++ [0]

/-- The Goldilocks prime the verifier works in. -/
def p : Nat := 18446744069414584321

theorem p_is_goldilocks : p = 2 ^ 64 - 2 ^ 32 + 1 := by decide

/-! ## Reduction lemmas, from `Nat.add_mod` and `Nat.mul_mod` -/

theorem reducing_the_right_summand_first_is_free (a b m : Nat) :
    (a + b % m) % m = (a + b) % m := by
  rw [Nat.add_mod a (b % m) m, Nat.mod_mod, ← Nat.add_mod]

theorem reducing_the_left_summand_first_is_free (a b m : Nat) :
    (a % m + b) % m = (a + b) % m := by
  rw [Nat.add_mod (a % m) b m, Nat.mod_mod, ← Nat.add_mod]

theorem reducing_the_left_factor_first_is_free (a b m : Nat) :
    (a % m * b) % m = (a * b) % m := by
  rw [Nat.mul_mod (a % m) b m, Nat.mod_mod, ← Nat.mul_mod]

theorem reducing_the_right_factor_first_is_free (a b m : Nat) :
    (a * (b % m)) % m = (a * b) % m := by
  rw [Nat.mul_mod a (b % m) m, Nat.mod_mod, ← Nat.mul_mod]

/-! ## Small lists -/

theorem no_coefficients_is_zero (m x : Nat) : eval m x [] = 0 := rfl

theorem one_coefficient_is_itself_reduced (m x c : Nat) : eval m x [c] = c % m := by
  simp only [eval, Nat.mul_zero, Nat.add_zero]

theorem at_zero_only_the_constant_is_left (m c : Nat) (cs : List Nat) :
    eval m 0 (c :: cs) = c % m := by
  simp only [eval, Nat.zero_mul, Nat.add_zero]

/-- A claim of degree below one does not see the point. -/
theorem a_constant_ignores_the_point (m x y c : Nat) : eval m x [c] = eval m y [c] := by
  simp only [one_coefficient_is_itself_reduced]

theorem the_empty_claim_ignores_the_point (m x y : Nat) : eval m x [] = eval m y [] := rfl

theorem a_claim_below_one_ignores_the_point (m x y : Nat) (cs : List Nat)
    (h : degreeBound cs ≤ 1) : eval m x cs = eval m y cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    cases cs with
    | nil => exact a_constant_ignores_the_point m x y c
    | cons d ds =>
      have h' : ds.length + 1 + 1 ≤ 1 := h
      omega

/-! ## The result is a residue -/

theorem the_value_is_below_the_modulus (m x : Nat) (cs : List Nat) (h : 0 < m) :
    eval m x cs < m := by
  cases cs with
  | nil =>
    simp only [eval]
    exact h
  | cons c cs =>
    simp only [eval]
    exact Nat.mod_lt _ h

theorem the_value_is_already_reduced (m x : Nat) (cs : List Nat) :
    eval m x cs % m = eval m x cs := by
  cases cs with
  | nil => simp only [eval, Nat.zero_mod]
  | cons c cs => simp only [eval, Nat.mod_mod]

theorem modulus_one_sends_everything_to_zero (x : Nat) (cs : List Nat) :
    eval 1 x cs = 0 := by
  have h := the_value_is_below_the_modulus 1 x cs (by decide)
  omega

/-! ## Zero coefficients on top -/

theorem a_trailing_zero_is_free (m x : Nat) (cs : List Nat) :
    eval m x (cs ++ [0]) = eval m x cs := by
  induction cs with
  | nil => simp only [List.nil_append, eval, Nat.mul_zero, Nat.add_zero, Nat.zero_mod]
  | cons c cs ih =>
    show (c + x * eval m x (cs ++ [0])) % m = (c + x * eval m x cs) % m
    rw [ih]

theorem padding_keeps_the_value (m x : Nat) (cs : List Nat) (k : Nat) :
    eval m x (pad cs k) = eval m x cs := by
  induction k with
  | zero => simp only [pad]
  | succ k ih => simp only [pad, a_trailing_zero_is_free, ih]

theorem the_zero_polynomial_is_zero (m x k : Nat) : eval m x (pad [] k) = 0 := by
  simp only [padding_keeps_the_value, eval]

theorem a_zero_coefficient_raises_the_bound (cs : List Nat) :
    degreeBound (cs ++ [0]) = degreeBound cs + 1 := by
  simp only [degreeBound, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]

theorem padding_adds_to_the_bound (cs : List Nat) (k : Nat) :
    degreeBound (pad cs k) = degreeBound cs + k := by
  induction k with
  | zero => simp only [pad, Nat.add_zero]
  | succ k ih =>
    simp only [pad]
    rw [a_zero_coefficient_raises_the_bound, ih, Nat.add_assoc]

/-- Padding raises the claimed bound and the price, never the value. -/
theorem padding_costs_a_step_per_zero (cs : List Nat) (k : Nat) :
    steps (pad cs k) = steps cs + k := padding_adds_to_the_bound cs k

theorem steps_are_the_degree_bound (cs : List Nat) : steps cs = degreeBound cs := rfl

end Shield.Horner
