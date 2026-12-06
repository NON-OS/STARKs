-- NONOS Operating System (AGPL-3.0-or-later)


/-! The first declarations of `Shield.Fold`, which imports this file: `p` to `the_order_is_lost_at_zero`. -/

namespace Shield.Fold

def p : Nat := 18446744069414584321

/-- One half in the field. -/
def inv2 : Nat := 9223372034707292161

/-- Subtraction modulo `p` that never goes below zero. -/
def sub (a b : Nat) : Nat := (a + (p - b % p)) % p

/-- The even part: the mean of the pair. -/
def even (a b : Nat) : Nat := (a + b) * inv2 % p

/-- The odd part: half the difference, divided by the coset point. -/
def odd (a b invx : Nat) : Nat := sub a b * inv2 % p * invx % p

def fold (a b beta invx : Nat) : Nat := (even a b + beta * odd a b invx) % p

/-! the constants -/

theorem p_pos : 0 < p := by decide

theorem inv2_halves : 2 * inv2 % p = 1 := by decide

/-- One half is the element just above the middle of the field. -/
theorem inv2_twice_is_one_past_p : inv2 + inv2 = p + 1 := by decide

theorem inv2_below_p : inv2 < p := by decide

/-! subtraction -/

theorem sub_plain : sub 6 4 = 2 := by decide

/-- Below zero it reduces to the top of the field instead of truncating. -/
theorem sub_reduces : sub 4 6 = p - 2 := by decide

theorem sub_zero_zero : sub 0 0 = 0 := by decide

theorem sub_top : sub (p - 1) 1 = p - 2 := by decide

theorem sub_lt (a b : Nat) : sub a b < p := by
  unfold sub
  exact Nat.mod_lt _ p_pos

/-- A reduced value minus itself is zero. -/
theorem sub_self (a : Nat) (h : a < p) : sub a a = 0 := by
  unfold sub
  rw [Nat.mod_eq_of_lt h]
  have e : a + (p - a) = p := by omega
  rw [e, Nat.mod_self]

/-! the two parts -/

theorem even_six_four : even 6 4 = 5 := by decide

theorem odd_six_four : odd 6 4 1 = 1 := by decide

/-- Reversed, the odd part is the negation of one. -/
theorem odd_four_six : odd 4 6 1 = p - 1 := by decide

theorem even_lt (a b : Nat) : even a b < p := by
  unfold even
  exact Nat.mod_lt _ p_pos

theorem odd_lt (a b invx : Nat) : odd a b invx < p := by
  unfold odd
  exact Nat.mod_lt _ p_pos

/-- The even part does not see the order of the pair. -/
theorem even_comm (a b : Nat) : even a b = even b a := by
  unfold even
  rw [Nat.add_comm a b]

/-- Equal values have no odd part. -/
theorem odd_of_equal (a invx : Nat) (h : a < p) : odd a a invx = 0 := by
  unfold odd
  rw [sub_self a h, Nat.zero_mul, Nat.zero_mod, Nat.zero_mul, Nat.zero_mod]

/-- A zero inverse would drop the odd part, so the verifier must never be handed one. -/
theorem odd_of_zero_inverse (a b : Nat) : odd a b 0 = 0 := by
  unfold odd
  rw [Nat.mul_zero, Nat.zero_mod]

/-- The mean of a reduced value with itself is the value. -/
theorem mean_of_equal (v : Nat) (h : v < p) : (v + v) * inv2 % p = v := by
  have h2 : inv2 + inv2 = p + 1 := inv2_twice_is_one_past_p
  have e : (v + v) * inv2 = v * p + v := by
    rw [Nat.add_mul, ← Nat.mul_add, h2, Nat.mul_add, Nat.mul_one]
  rw [e, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod, Nat.zero_add,
    Nat.mod_mod, Nat.mod_eq_of_lt h]

theorem mean_of_six : (6 + 6) * inv2 % p = 6 := by decide

/-! the fold on concrete pairs -/

/-- A zero challenge keeps the mean. -/
theorem fold_six_four_at_zero : fold 6 4 0 1 = 5 := by decide

theorem fold_six_four_at_one : fold 6 4 1 1 = 6 := by decide

/-- The order of the pair reaches the result through the odd part. -/
theorem fold_four_six_at_one : fold 4 6 1 1 = 4 := by decide

theorem the_order_matters : fold 6 4 1 1 ≠ fold 4 6 1 1 := by decide

/-- At a zero challenge the order no longer matters. -/
theorem the_order_is_lost_at_zero : fold 6 4 0 1 = fold 4 6 0 1 := by decide

end Shield.Fold
