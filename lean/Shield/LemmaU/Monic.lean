-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Reduce

/-!
# Products of monic polynomials

The product of X^d1 + m1 and X^d2 + m2 is X^(d1 + d2) plus its coefficients
below d1 + d2 (`monic_mul`), and congruence depends on the modulus only up
to `Eqv`, so every lemma of Reduce.lean applies to a product of monics.
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F)

/-- The coefficients of p below d. -/
def low (p : List F) (d : Nat) : List F := (List.range d).map (c K p)

theorem length_low (p : List F) (d : Nat) : (low K p d).length = d := by simp [low]

theorem c_low (p : List F) {d n : Nat} (h : n < d) : c K (low K p d) n = c K p n := by
  simp [low, c, List.getD_eq_getElem?_getD, h]

theorem c_monic_lt : ∀ (m : List F) {n : Nat}, n < m.length → c K (monic K m) n = c K m n
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: m, n, h => by
    cases n with
    | zero => simp only [monic, List.cons_append, c_cons_zero]
    | succ n =>
      have := c_monic_lt m (n := n) (by simp at h; omega)
      simp only [monic, List.cons_append, c_cons_succ] at this ⊢
      exact this

/-- The top of a product of monics: one at d1 + d2. -/
theorem c_mul_monic_at (m2 : List F) : ∀ m1 : List F,
    c K (mulP K (monic K m1) (monic K m2)) (m1.length + m2.length) = K.one
  | [] => by
    rw [show monic K ([] : List F) = [K.one] from rfl, mulP_single_left K _ _ _, c_smulP, Fld.one_mul]
    simp only [List.length_nil, Nat.zero_add]
    exact c_monic_top K m2
  | a :: m1 => by
    show c K (mulP K (a :: monic K m1) (monic K m2)) ((m1.length + 1) + m2.length) = K.one
    rw [Nat.add_right_comm]
    simp only [mulP, c_addP, c_smulP, c_shiftP_succ]
    rw [c_monic_high K m2 (by omega), K.mul_zero, Fld.zero_add, c_mul_monic_at m2 m1]

/-- Zero above d1 + d2. -/
theorem c_mul_monic_above (m2 : List F) : ∀ (m1 : List F) (n : Nat), m1.length + m2.length < n →
    c K (mulP K (monic K m1) (monic K m2)) n = K.zero
  | [], n, h => by
    rw [show monic K ([] : List F) = [K.one] from rfl, mulP_single_left K _ _ _, c_smulP, Fld.one_mul]
    simp only [List.length_nil, Nat.zero_add] at h
    exact c_monic_high K m2 h
  | a :: m1, n, h => by
    show c K (mulP K (a :: monic K m1) (monic K m2)) n = K.zero
    simp only [List.length_cons] at h
    cases n with
    | zero => exact absurd h (by omega)
    | succ n =>
      simp only [mulP, c_addP, c_smulP, c_shiftP_succ]
      rw [c_monic_high K m2 (by omega), K.mul_zero, Fld.zero_add, c_mul_monic_above m2 m1 n (by omega)]

theorem monic_mul (m1 m2 : List F) :
    Eqv K (mulP K (monic K m1) (monic K m2))
      (monic K (low K (mulP K (monic K m1) (monic K m2)) (m1.length + m2.length))) := fun n => by
  have hl := length_low K (mulP K (monic K m1) (monic K m2)) (m1.length + m2.length)
  rcases Nat.lt_or_ge n (m1.length + m2.length) with lt | ge
  · rw [c_monic_lt K _ (by rw [hl]; exact lt), c_low K _ lt]
  · rcases Nat.eq_or_lt_of_le ge with e | gt
    · have := c_monic_top K (low K (mulP K (monic K m1) (monic K m2)) (m1.length + m2.length))
      rw [hl] at this
      rw [← e, this, c_mul_monic_at]
    · rw [c_mul_monic_above K m2 m1 n gt, c_monic_high K _ (by rw [hl]; exact gt)]

theorem div_congr_mod {M M' f : List F} (h : Eqv K M M') (hf : Div K M f) : Div K M' f :=
  let ⟨Q, hQ⟩ := hf
  ⟨Q, eqv_trans K hQ (mulP_congr_right K Q h)⟩

theorem cong_congr_mod {M M' p q : List F} (h : Eqv K M M') (hc : CongM K M p q) : CongM K M' p q :=
  div_congr_mod K h hc

end Shield.LemmaU
