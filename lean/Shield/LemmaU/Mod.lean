-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Ring

/-!
# Congruence modulo a polynomial

`Div K M f`: f is a multiple of M, up to `Eqv`. `CongM K M p q`: p - q is
a multiple of M. Multiples are closed under sum, negation, the shift and a
product by any polynomial, so the congruence is an equivalence that every
product respects.
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F)

/-- f is a multiple of M. -/
def Div (M f : List F) : Prop := ∃ Q, Eqv K f (mulP K Q M)

/-- p and q agree modulo M. -/
def CongM (M p q : List F) : Prop := Div K M (addP K p (negP K q))

theorem mulP_single_left (t : F) (p : List F) : Eqv K (mulP K [t] p) (smulP K t p) :=
  eqv_trans K (addP_congr K (eqv_refl K _) (shiftP_nil K)) (addP_nil K _)

theorem negP_eqv_smulP (p : List F) : Eqv K (negP K p) (smulP K (K.neg K.one) p) := fun n => by
  simp only [c_negP, c_smulP, Fld.neg_one_mul]

theorem div_nil (M : List F) : Div K M [] := ⟨[], eqv_refl K _⟩

theorem div_eqv {M f f' : List F} (h : Eqv K f f') (hf : Div K M f) : Div K M f' :=
  let ⟨Q, hQ⟩ := hf
  ⟨Q, eqv_trans K (eqv_symm K h) hQ⟩

theorem div_smul (t : F) (M : List F) : Div K M (smulP K t M) :=
  ⟨[t], eqv_symm K (mulP_single_left K t M)⟩

theorem div_add {M f g : List F} (hf : Div K M f) (hg : Div K M g) : Div K M (addP K f g) :=
  let ⟨Q, hQ⟩ := hf
  let ⟨R, hR⟩ := hg
  ⟨addP K Q R, eqv_trans K (addP_congr K hQ hR) (eqv_symm K (mulP_addP_left K Q R M))⟩

theorem div_neg {M f : List F} (hf : Div K M f) : Div K M (negP K f) :=
  let ⟨Q, hQ⟩ := hf
  ⟨smulP K (K.neg K.one) Q, eqv_trans K (negP_eqv_smulP K f)
    (eqv_trans K (smulP_congr K _ hQ) (eqv_symm K (mulP_smulP_left K _ Q M)))⟩

theorem div_mul (P : List F) {M f : List F} (hf : Div K M f) : Div K M (mulP K P f) :=
  let ⟨Q, hQ⟩ := hf
  ⟨mulP K P Q, eqv_trans K (mulP_congr_right K P hQ) (eqv_symm K (mulP_assoc K P Q M))⟩

theorem div_shift {M f : List F} (hf : Div K M f) : Div K M (shiftP K f) :=
  let ⟨Q, hQ⟩ := hf
  ⟨shiftP K Q, eqv_trans K (shiftP_congr K hQ) (eqv_symm K (mulP_shiftP_left K Q M))⟩

theorem cong_of_eqv {M p q : List F} (h : Eqv K p q) : CongM K M p q :=
  div_eqv K (fun n => by simp only [c_nil, c_addP, c_negP, h n, K.add_neg]) (div_nil K M)

theorem cong_refl (M p : List F) : CongM K M p p := cong_of_eqv K (eqv_refl K p)

theorem cong_symm {M p q : List F} (h : CongM K M p q) : CongM K M q p :=
  div_eqv K (fun n => by
    simp only [c_negP, c_addP, Fld.neg_add, Fld.neg_neg]
    exact K.add_comm _ _) (div_neg K h)

theorem cong_trans {M p q r : List F} (h : CongM K M p q) (h' : CongM K M q r) : CongM K M p r :=
  div_eqv K (fun n => by simp only [c_addP, c_negP, Fld.sub_add_sub]) (div_add K h h')

theorem mulP_negP_right (P q : List F) : Eqv K (mulP K P (negP K q)) (negP K (mulP K P q)) :=
  eqv_trans K (mulP_congr_right K P (negP_eqv_smulP K q))
    (eqv_trans K (mulP_smulP_right K _ P q) (eqv_symm K (negP_eqv_smulP K _)))

/-- A product respects the congruence. -/
theorem cong_mul (P : List F) {M p q : List F} (h : CongM K M p q) :
    CongM K M (mulP K P p) (mulP K P q) :=
  div_eqv K (eqv_trans K (mulP_addP_right K P p _)
    (addP_congr K (eqv_refl K _) (mulP_negP_right K P q))) (div_mul K P h)

theorem cong_mul_right (P : List F) {M p q : List F} (h : CongM K M p q) :
    CongM K M (mulP K p P) (mulP K q P) :=
  cong_trans K (cong_of_eqv K (mulP_comm K p P))
    (cong_trans K (cong_mul K P h) (cong_of_eqv K (mulP_comm K P q)))

theorem cong_cons (a : F) {M p q : List F} (h : CongM K M p q) : CongM K M (a :: p) (a :: q) :=
  div_eqv K (fun n => by
    cases n with
    | zero => simp only [c_shiftP_zero, c_addP, c_negP, c_cons_zero, K.add_neg]
    | succ n => simp only [c_shiftP_succ, c_addP, c_negP, c_cons_succ]) (div_shift K h)

end Shield.LemmaU
