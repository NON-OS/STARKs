-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Monic

/-!
# The Chinese remainder theorem for two coprime moduli

`Unit K M N`: N is invertible modulo M. When N is a unit modulo M, so is M
modulo N (`unit_swap`); then every pair of residues has a common lift
(`crt`), a polynomial divisible by both is divisible by the product
(`div_both`), and a unit modulo each is a unit modulo the product.
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F)

/-- N is a unit modulo M. -/
def Unit (M N : List F) : Prop := ∃ B, CongM K M (mulP K B N) [K.one]

theorem mulP_one_left (p : List F) : Eqv K (mulP K [K.one] p) p :=
  eqv_trans K (mulP_single_left K _ p) (fun n => by simp only [c_smulP, Fld.one_mul])

theorem rearr4 (a b c d : List F) :
    Eqv K (mulP K (mulP K a b) (mulP K c d)) (mulP K (mulP K a c) (mulP K b d)) :=
  eqv_trans K (mulP_assoc K a b _) (eqv_trans K (mulP_congr_right K a
    (eqv_trans K (eqv_symm K (mulP_assoc K b c d)) (eqv_trans K (mulP_congr_left K d (mulP_comm K b c))
      (mulP_assoc K c b d)))) (eqv_symm K (mulP_assoc K a c _)))

theorem div_left_factor {M N f : List F} (h : Div K (mulP K M N) f) : Div K M f :=
  let ⟨Q, hQ⟩ := h
  ⟨mulP K Q N, eqv_trans K hQ (eqv_trans K (mulP_congr_right K Q (mulP_comm K M N))
    (eqv_symm K (mulP_assoc K Q N M)))⟩

theorem div_right_factor {M N f : List F} (h : Div K (mulP K M N) f) : Div K N f :=
  div_left_factor K (div_congr_mod K (mulP_comm K M N) h)

theorem div_mul_mod (A M t : List F) : Div K M (mulP K (mulP K A M) t) :=
  ⟨mulP K A t, eqv_trans K (mulP_assoc K A M t) (eqv_trans K (mulP_congr_right K A (mulP_comm K M t))
    (eqv_symm K (mulP_assoc K A t M)))⟩

theorem cong_nil_of_div {M x : List F} (h : Div K M x) : CongM K M x [] :=
  div_eqv K (eqv_symm K (addP_nil K x)) h

theorem cong_add {M p p' q q' : List F} (h : CongM K M p p') (h' : CongM K M q q') :
    CongM K M (addP K p q) (addP K p' q') :=
  div_eqv K (fun n => by simp only [c_addP, c_negP, Fld.add_sub_add]) (div_add K h h')

theorem mulP_negP_left (Q M : List F) : Eqv K (mulP K (negP K Q) M) (negP K (mulP K Q M)) :=
  eqv_trans K (mulP_comm K _ M) (eqv_trans K (mulP_negP_right K M Q) (negP_congr K (mulP_comm K M Q)))

theorem unit_swap {M N : List F} (h : Unit K M N) : Unit K N M := by
  obtain ⟨B, Q, hQ⟩ := h
  refine ⟨negP K Q, div_eqv K (fun n => ?_) (div_neg K ⟨B, eqv_refl K (mulP K B N)⟩)⟩
  rw [c_addP, c_negP, mulP_negP_left K Q M n, c_negP, ← hQ n, c_addP, c_negP, Fld.neg_sub_add]

theorem unit_mul {M N1 N2 : List F} (h1 : Unit K M N1) (h2 : Unit K M N2) : Unit K M (mulP K N1 N2) := by
  obtain ⟨B1, h1⟩ := h1
  obtain ⟨B2, h2⟩ := h2
  refine ⟨mulP K B1 B2, cong_trans K (cong_of_eqv K (rearr4 K B1 B2 N1 N2)) ?_⟩
  refine cong_trans K (cong_mul K _ h2) (cong_trans K (cong_of_eqv K ?_) h1)
  exact eqv_trans K (mulP_comm K _ _) (mulP_one_left K _)

theorem crt {M N : List F} (h : Unit K M N) (t1 t2 : List F) :
    ∃ t, CongM K M t t1 ∧ CongM K N t t2 := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨A, hA⟩ := unit_swap K ⟨B, hB⟩
  refine ⟨addP K (mulP K (mulP K B N) t1) (mulP K (mulP K A M) t2), ?_, ?_⟩
  · refine cong_trans K (cong_add K (cong_trans K (cong_mul_right K t1 hB)
      (cong_of_eqv K (mulP_one_left K t1))) (cong_nil_of_div K (div_mul_mod K A M t2))) ?_
    exact cong_of_eqv K (addP_nil K t1)
  · refine cong_trans K (cong_add K (cong_nil_of_div K (div_mul_mod K B N t1))
      (cong_trans K (cong_mul_right K t2 hA) (cong_of_eqv K (mulP_one_left K t2)))) ?_
    exact cong_of_eqv K (fun n => by simp [addP])

theorem div_both {M N f : List F} (h : Unit K M N) (h1 : Div K M f) (h2 : Div K N f) :
    Div K (mulP K M N) f := by
  obtain ⟨B, Q, hQ⟩ := h
  obtain ⟨Q1, hQ1⟩ := h1
  obtain ⟨Q2, hQ2⟩ := h2
  have hX : Div K (mulP K M N) (mulP K (mulP K B N) f) :=
    div_congr_mod K (mulP_comm K N M) ⟨mulP K B Q1, eqv_trans K (mulP_congr_right K _ hQ1) (rearr4 K B N Q1 M)⟩
  have hY : Div K (mulP K M N) (mulP K (mulP K Q M) f) :=
    ⟨mulP K Q Q2, eqv_trans K (mulP_congr_right K _ hQ2) (rearr4 K Q M Q2 N)⟩
  have e : Eqv K (mulP K (mulP K Q M) f) (addP K (mulP K (mulP K B N) f) (negP K f)) :=
    eqv_trans K (mulP_congr_left K f (eqv_symm K hQ)) (eqv_trans K (mulP_addP_left K _ _ f)
      (addP_congr K (eqv_refl K _) (eqv_trans K (mulP_single_left K _ f) (eqv_symm K (negP_eqv_smulP K f)))))
  refine div_eqv K (fun n => ?_) (div_add K hX (div_neg K hY))
  rw [c_addP, c_negP, e n, c_addP, c_negP, Fld.add_neg_sub]

/-- A unit modulo each of two coprime moduli is a unit modulo their product. -/
theorem unit_of_both {M N Z : List F} (h : Unit K M N) (hM : Unit K M Z) (hN : Unit K N Z) :
    Unit K (mulP K M N) Z := by
  obtain ⟨B1, h1⟩ := hM
  obtain ⟨B2, h2⟩ := hN
  obtain ⟨C, hC1, hC2⟩ := crt K h B1 B2
  exact ⟨C, div_both K h (cong_trans K (cong_mul_right K Z hC1) h1)
    (cong_trans K (cong_mul_right K Z hC2) h2)⟩

end Shield.LemmaU
