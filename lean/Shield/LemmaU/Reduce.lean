-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Mod

/-!
# Reduction by a monic polynomial

`monic K m` is X^d + m, d the length of m. `reduceM K m p` has length at
most d and is congruent to p modulo it (Horner order: one subtraction of a
multiple of the monic a coefficient). Two polynomials of length at most d
that are congruent are equal: a nonzero multiple of a monic of degree d has
a coefficient at d or above. No decidable equality on F is used.
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F)

/-- X^d + m, d the length of m. -/
def monic (m : List F) : List F := m ++ [K.one]

/-- The coefficients below d. -/
def trunc {F : Type} : Nat → List F → List F
  | 0, _ => []
  | _ + 1, [] => []
  | d + 1, a :: p => a :: trunc d p

theorem length_trunc {F : Type} : ∀ (d : Nat) (p : List F), (trunc d p).length ≤ d
  | 0, _ => by simp [trunc]
  | _ + 1, [] => by simp [trunc]
  | d + 1, _ :: p => by simp [trunc]; exact length_trunc d p

theorem c_trunc : ∀ (d : Nat) (p : List F) (n : Nat),
    c K (trunc d p) n = if n < d then c K p n else K.zero
  | 0, p, n => by simp [trunc, c_nil]
  | _ + 1, [], n => by simp [trunc, c_nil]
  | _ + 1, a :: p, 0 => by simp [trunc, c_cons_zero]
  | d + 1, a :: p, n + 1 => by simp [trunc, c_cons_succ, c_trunc d p n]

theorem length_monic (m : List F) : (monic K m).length = m.length + 1 := by simp [monic]

theorem c_monic_top : ∀ m : List F, c K (monic K m) m.length = K.one
  | [] => by simp [monic, c_cons_zero]
  | a :: m => by
    have := c_monic_top m
    simp only [monic, List.cons_append, List.length_cons, c_cons_succ] at this ⊢
    exact this

theorem c_monic_high (m : List F) {n : Nat} (h : m.length < n) : c K (monic K m) n = K.zero :=
  c_ge K _ (by rw [length_monic]; omega)

/-- a :: r less the multiple of the monic that clears its coefficient at d, cut below d. -/
def step (m : List F) (a : F) (r : List F) : List F :=
  trunc m.length (addP K (a :: r) (negP K (smulP K (c K (a :: r) m.length) (monic K m))))

def reduceM (m : List F) : List F → List F
  | [] => []
  | a :: p => step K m a (reduceM m p)

theorem length_reduceM (m : List F) : ∀ p : List F, (reduceM K m p).length ≤ m.length
  | [] => Nat.zero_le _
  | _ :: _ => length_trunc _ _

theorem step_cong (m : List F) (a : F) {r : List F} (hr : r.length ≤ m.length) :
    CongM K (monic K m) (a :: r) (step K m a r) := by
  let t := c K (a :: r) m.length
  let u := addP K (a :: r) (negP K (smulP K t (monic K m)))
  have high : ∀ n, m.length ≤ n → c K u n = K.zero := fun n hn => by
    simp only [u, c_addP, c_negP, c_smulP]
    rcases Nat.eq_or_lt_of_le hn with e | lt
    · subst e; rw [c_monic_top, K.mul_one, K.add_neg]
    · rw [c_monic_high K m lt, c_ge K (a :: r) (by simp; omega), K.mul_zero, Fld.neg_zero, K.add_zero]
  have tr : Eqv K (trunc m.length u) u := fun n => by
    rw [c_trunc]
    split
    · rfl
    · exact (high n (by omega)).symm
  refine div_eqv K (fun n => ?_) (div_smul K t (monic K m))
  show c K (smulP K t (monic K m)) n = c K (addP K (a :: r) (negP K (trunc m.length u))) n
  rw [c_addP, c_negP, tr n]
  simp only [u, c_addP, c_negP, Fld.add_neg_sub]

theorem reduce_cong (m : List F) : ∀ p : List F, CongM K (monic K m) p (reduceM K m p)
  | [] => cong_refl K _ _
  | a :: p => cong_trans K (cong_cons K a (reduce_cong m p)) (step_cong K m a (length_reduceM K m p))

/-- A multiple of the monic with no coefficient at d or above is zero. -/
theorem mul_monic_zero (m : List F) : ∀ Q : List F,
    (∀ n, m.length ≤ n → c K (mulP K Q (monic K m)) n = K.zero) → IsZero K Q
  | [], _ => isZero_nil K
  | b :: Q, h => by
    have hc : ∀ n, c K (mulP K (b :: Q) (monic K m)) n =
        K.add (K.mul b (c K (monic K m) n)) (c K (shiftP K (mulP K Q (monic K m))) n) := fun n => by
      simp only [mulP, c_addP, c_smulP]
    have hQ : IsZero K Q := mul_monic_zero m Q fun n hn => by
      have := h (n + 1) (by omega)
      rw [hc, c_monic_high K m (by omega), K.mul_zero, Fld.zero_add, c_shiftP_succ] at this
      exact this
    have h0 : Eqv K (shiftP K (mulP K Q (monic K m))) [] :=
      eqv_trans K (shiftP_congr K (mulP_eqv_nil_left K _ (eqv_nil_of_isZero K hQ))) (shiftP_nil K)
    have hb : b = K.zero := by
      have := h m.length (Nat.le_refl _)
      rw [hc, c_monic_top, K.mul_one, h0, c_nil, K.add_zero] at this
      exact this
    intro n
    cases n with
    | zero => rw [c_cons_zero]; exact hb
    | succ n => rw [c_cons_succ]; exact hQ n

/-- Congruent polynomials of length at most d are equal. -/
theorem cong_unique (m : List F) {p q : List F} (hp : p.length ≤ m.length) (hq : q.length ≤ m.length)
    (h : CongM K (monic K m) p q) : Eqv K p q := by
  obtain ⟨Q, hQ⟩ := h
  have hz := mul_monic_zero K m Q fun n hn => by
    rw [← hQ n, c_addP, c_negP, c_ge K p (by omega), c_ge K q (by omega), Fld.neg_zero, K.add_zero]
  have h0 := eqv_trans K hQ (mulP_eqv_nil_left K _ (eqv_nil_of_isZero K hz))
  intro n
  have := h0 n
  rw [c_addP, c_negP, c_nil] at this
  exact K.eq_of_sub_eq_zero this

end Shield.LemmaU
