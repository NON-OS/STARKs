-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Poly

/-!
# The polynomial ring laws, up to `Eqv`

Every operation respects `Eqv`; the product distributes over the sum and
commutes with scaling and the shift, on either side; it is commutative and
associative. All of it is read off the coefficient lemmas of Poly.lean.
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F)

theorem addP_congr {p p' q q' : List F} (hp : Eqv K p p') (hq : Eqv K q q') :
    Eqv K (addP K p q) (addP K p' q') := fun n => by simp [c_addP, hp n, hq n]

theorem smulP_congr (a : F) {p p' : List F} (hp : Eqv K p p') : Eqv K (smulP K a p) (smulP K a p') :=
  fun n => by simp [c_smulP, hp n]

theorem negP_congr {p p' : List F} (hp : Eqv K p p') : Eqv K (negP K p) (negP K p') :=
  fun n => by simp [c_negP, hp n]

theorem shiftP_congr {p p' : List F} (hp : Eqv K p p') : Eqv K (shiftP K p) (shiftP K p') := fun n => by
  cases n with
  | zero => simp [c_shiftP_zero]
  | succ n => simp [c_shiftP_succ, hp n]

theorem addP_comm (p q : List F) : Eqv K (addP K p q) (addP K q p) := fun n => by
  simp [c_addP, K.add_comm]

theorem addP_assoc (p q r : List F) : Eqv K (addP K (addP K p q) r) (addP K p (addP K q r)) := fun n => by
  simp [c_addP, K.add_assoc]

theorem addP_nil (p : List F) : Eqv K (addP K p []) p := fun n => by simp [c_addP, c_nil, K.add_zero]

/-- The zero polynomial, in any length. -/
def IsZero (p : List F) : Prop := ∀ n, c K p n = K.zero

theorem isZero_nil : IsZero K ([] : List F) := c_nil K

theorem eqv_nil_of_isZero {p : List F} (h : IsZero K p) : Eqv K p [] := fun n => by rw [h n, c_nil]

theorem shiftP_nil : Eqv K (shiftP K ([] : List F)) [] := fun n => by
  cases n with
  | zero => simp [c_shiftP_zero, c_nil]
  | succ n => simp [c_shiftP_succ, c_nil]

theorem smulP_nil (a : F) : smulP K a ([] : List F) = [] := rfl

theorem smulP_zero (p : List F) : Eqv K (smulP K K.zero p) [] := fun n => by
  simp [c_smulP, K.zero_mul, c_nil]

theorem mulP_congr_right (p : List F) {q q' : List F} (h : Eqv K q q') : Eqv K (mulP K p q) (mulP K p q') := by
  induction p with
  | nil => exact eqv_refl K _
  | cons a p ih => exact addP_congr K (smulP_congr K a h) (shiftP_congr K ih)

theorem mulP_eqv_nil_left : ∀ {p : List F} (q : List F), Eqv K p [] → Eqv K (mulP K p q) []
  | [], _, _ => eqv_refl K _
  | a :: p, q, h => by
    have ha : a = K.zero := by have := h 0; simpa [c_cons_zero, c_nil] using this
    have hp : Eqv K p [] := fun n => by have := h (n + 1); simpa [c_cons_succ, c_nil] using this
    subst ha
    have ih := mulP_eqv_nil_left q hp
    refine eqv_trans K (addP_congr K (smulP_zero K q) (shiftP_congr K ih)) ?_
    exact eqv_trans K (addP_congr K (eqv_refl K []) (shiftP_nil K)) (addP_nil K [])

theorem mulP_congr_left : ∀ {p p' : List F} (q : List F), Eqv K p p' → Eqv K (mulP K p q) (mulP K p' q)
  | [], p', q, h => eqv_symm K (mulP_eqv_nil_left K q (eqv_symm K h))
  | a :: p, [], q, h => mulP_eqv_nil_left K q h
  | a :: p, a' :: p', q, h => by
    have ha : a = a' := by have := h 0; simpa [c_cons_zero] using this
    have hp : Eqv K p p' := fun n => by have := h (n + 1); simpa [c_cons_succ] using this
    subst ha
    exact addP_congr K (eqv_refl K _) (shiftP_congr K (mulP_congr_left q hp))

theorem mulP_congr {p p' q q' : List F} (hp : Eqv K p p') (hq : Eqv K q q') :
    Eqv K (mulP K p q) (mulP K p' q') :=
  eqv_trans K (mulP_congr_left K q hp) (mulP_congr_right K p' hq)

theorem mulP_addP_left : ∀ (p p' q : List F),
    Eqv K (mulP K (addP K p p') q) (addP K (mulP K p q) (mulP K p' q))
  | [], p', q => fun n => by simp [addP, mulP, c_addP, c_nil, K.zero_add]
  | a :: p, [], q => eqv_symm K (addP_nil K _)
  | a :: p, b :: p', q => fun n => by
    have ih := mulP_addP_left p p' q
    cases n with
    | zero =>
      simp only [addP, mulP, c_addP, c_smulP, shiftP, c_cons_zero, K.add_zero, Fld.add_mul]
    | succ n =>
      simp only [addP, mulP, c_addP, c_smulP, shiftP, c_cons_succ, ih n, Fld.add_mul]
      exact K.add_add_add_comm _ _ _ _

theorem mulP_smulP_left (a : F) : ∀ (p q : List F), Eqv K (mulP K (smulP K a p) q) (smulP K a (mulP K p q))
  | [], q => fun n => by simp [smulP, mulP, c_nil]
  | b :: p, q => fun n => by
    have ih := mulP_smulP_left a p q
    show c K (mulP K (K.mul a b :: smulP K a p) q) n = _
    simp only [mulP, c_addP, c_smulP, K.mul_add, K.mul_assoc]
    cases n with
    | zero => simp only [c_shiftP_zero, K.mul_zero]
    | succ n => simp only [c_shiftP_succ, ih n, c_smulP]

theorem mulP_shiftP_left (p q : List F) : Eqv K (mulP K (shiftP K p) q) (shiftP K (mulP K p q)) :=
  eqv_trans K (addP_congr K (smulP_zero K q) (eqv_refl K _)) (eqv_refl K _)

theorem mulP_nil_right : ∀ p : List F, Eqv K (mulP K p []) []
  | [] => eqv_refl K _
  | _ :: p => eqv_trans K (addP_congr K (eqv_refl K []) (shiftP_congr K (mulP_nil_right p)))
      (shiftP_nil K)

theorem mulP_addP_right : ∀ (p q q' : List F),
    Eqv K (mulP K p (addP K q q')) (addP K (mulP K p q) (mulP K p q'))
  | [], q, q' => fun n => by simp [mulP, addP]
  | a :: p, q, q' => fun n => by
    have ih := mulP_addP_right p q q'
    cases n with
    | zero => simp only [mulP, c_addP, c_smulP, shiftP, c_cons_zero, K.add_zero, K.mul_add]
    | succ n =>
      simp only [mulP, c_addP, c_smulP, shiftP, c_cons_succ, ih n, K.mul_add]
      exact K.add_add_add_comm _ _ _ _

theorem mulP_smulP_right (a : F) : ∀ (p q : List F), Eqv K (mulP K p (smulP K a q)) (smulP K a (mulP K p q))
  | [], q => fun n => by simp [smulP, mulP]
  | b :: p, q => fun n => by
    have ih := mulP_smulP_right a p q
    cases n with
    | zero =>
      simp only [mulP, c_addP, c_smulP, shiftP, c_cons_zero, K.add_zero, K.mul_zero, ← K.mul_assoc, K.mul_comm b a]
    | succ n =>
      simp only [mulP, c_addP, c_smulP, shiftP, c_cons_succ, ih n, K.mul_add, ← K.mul_assoc, K.mul_comm b a]

theorem mulP_shiftP_right : ∀ (p q : List F), Eqv K (mulP K p (shiftP K q)) (shiftP K (mulP K p q))
  | [], q => shiftP_nil K |> eqv_symm K
  | a :: p, q => fun n => by
    have ih := mulP_shiftP_right p q
    simp only [mulP, c_addP, c_smulP]
    cases n with
    | zero => simp only [c_shiftP_zero, K.mul_zero, K.add_zero]
    | succ n => simp only [c_shiftP_succ, c_addP, c_smulP, ih n]

/-- a :: p is a + X p. -/
theorem cons_eqv (a : F) (p : List F) : Eqv K (a :: p) (addP K [a] (shiftP K p)) := fun n => by
  cases n with
  | zero => simp [c_addP, c_cons_zero, shiftP, K.add_zero]
  | succ n => simp [c_addP, c_cons_succ, shiftP, c_nil, K.zero_add]

theorem mulP_single_right (a : F) : ∀ p : List F, Eqv K (mulP K p [a]) (smulP K a p)
  | [] => eqv_refl K _
  | b :: p => fun n => by
    have ih := mulP_single_right a p
    cases n with
    | zero => simp only [mulP, c_addP, c_smulP, shiftP, smulP, List.map, c_cons_zero, K.add_zero, K.mul_comm]
    | succ n =>
      have := ih n
      simp only [smulP] at this
      simp only [mulP, c_addP, c_smulP, shiftP, smulP, List.map, c_cons_succ, this, c_nil, K.mul_zero, K.zero_add]

theorem mulP_comm : ∀ p q : List F, Eqv K (mulP K p q) (mulP K q p)
  | [], q => eqv_symm K (mulP_nil_right K q)
  | a :: p, q => by
    have ih := mulP_comm p q
    refine eqv_symm K ?_
    refine eqv_trans K (mulP_congr_right K q (cons_eqv K a p)) ?_
    refine eqv_trans K (mulP_addP_right K q _ _) ?_
    refine addP_congr K (mulP_single_right K a q) ?_
    exact eqv_trans K (mulP_shiftP_right K q p) (shiftP_congr K (eqv_symm K ih))

theorem mulP_assoc : ∀ p q r : List F, Eqv K (mulP K (mulP K p q) r) (mulP K p (mulP K q r))
  | [], q, r => eqv_refl K _
  | a :: p, q, r => by
    have ih := mulP_assoc p q r
    refine eqv_trans K (mulP_addP_left K _ _ r) ?_
    refine addP_congr K (mulP_smulP_left K a q r) ?_
    exact eqv_trans K (mulP_shiftP_left K _ r) (shiftP_congr K ih)

end Shield.LemmaU
