-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Reduce

/-!
# Lemma U, the reduction step

For a monic M of degree d and a Z that is a unit modulo M (Z W congruent
to 1), the map g -> Z g mod M, from the polynomials of length at most r,
reaches every residue exactly when r >= d.

This is the step of docs/04 section 4.1 Lemma U after the Chinese
remainder theorem: there M is the product of the X - x_i and the minimal
polynomials of z and gz, d = s + 3c, r = |R|, and Z = Z_(H\R). Still on
paper, for part (a): that the residues modulo M are the product of the
residues modulo each factor (CRT), so onto modulo M is onto the values,
and that Z_(H\R) is a unit modulo M because no root of M lies in H.
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F)

theorem length_xpow : ∀ r : Nat, (xpow K r).length = r + 1
  | 0 => rfl
  | r + 1 => by simp [xpow, shiftP, length_xpow r]

theorem c_xpow_self : ∀ r : Nat, c K (xpow K r) r = K.one
  | 0 => c_cons_zero K _ _
  | r + 1 => by simp only [xpow, c_shiftP_succ]; exact c_xpow_self r

/-- W (Z p) is p modulo M, when Z W is 1 modulo M. -/
theorem unit_cancel {M Z W : List F} (hZW : CongM K M (mulP K Z W) [K.one]) (p : List F) :
    CongM K M (mulP K W (mulP K Z p)) p :=
  have e : Eqv K (mulP K W (mulP K Z p)) (mulP K (mulP K Z W) p) :=
    eqv_trans K (eqv_symm K (mulP_assoc K W Z p)) (mulP_congr_left K p (mulP_comm K W Z))
  cong_trans K (cong_of_eqv K e)
    (cong_trans K (cong_mul_right K p hZW) (cong_of_eqv K (eqv_trans K (mulP_single_left K _ p)
      (fun n => by simp only [c_smulP, Fld.one_mul]))))

/-- Lemma U, reduction step: onto the residues exactly when r >= d. -/
theorem onto_iff (m Z W : List F) (hZW : CongM K (monic K m) (mulP K Z W) [K.one]) (r : Nat) :
    (∀ t : List F, ∃ g : List F, g.length ≤ r ∧ CongM K (monic K m) (mulP K Z g) t) ↔
      m.length ≤ r := by
  constructor
  · intro h
    refine (Nat.lt_or_ge r m.length).elim (fun hlt => ?_) id
    obtain ⟨g, hg, hc⟩ := h (mulP K Z (xpow K r))
    have hgx : CongM K (monic K m) g (xpow K r) :=
      cong_trans K (cong_symm K (unit_cancel K hZW g))
        (cong_trans K (cong_mul K W hc) (unit_cancel K hZW _))
    have e := cong_unique K m (by omega) (by rw [length_xpow]; omega) hgx r
    rw [c_ge K g hg, c_xpow_self] at e
    exact absurd e K.zero_ne_one
  · intro hd t
    refine ⟨reduceM K m (mulP K W t), Nat.le_trans (length_reduceM K m _) hd, ?_⟩
    have hW : CongM K (monic K m) (mulP K W (mulP K Z t)) t := unit_cancel K hZW t
    refine cong_trans K (cong_mul K Z (cong_symm K (reduce_cong K m _))) ?_
    have e : Eqv K (mulP K Z (mulP K W t)) (mulP K W (mulP K Z t)) :=
      eqv_trans K (eqv_symm K (mulP_assoc K Z W t))
        (eqv_trans K (mulP_congr_left K t (mulP_comm K Z W)) (mulP_assoc K W Z t))
    exact cong_trans K (cong_of_eqv K e) hW

/-- The same, on reduced residues: every t of length at most d is reduceM (Z g). -/
theorem onto_reduced (m Z W : List F) (hZW : CongM K (monic K m) (mulP K Z W) [K.one]) {r : Nat}
    (hd : m.length ≤ r) {t : List F} (ht : t.length ≤ m.length) :
    ∃ g : List F, g.length ≤ r ∧ Eqv K (reduceM K m (mulP K Z g)) t :=
  let ⟨g, hg, hc⟩ := (onto_iff K m Z W hZW r).2 hd t
  ⟨g, hg, cong_unique K m (length_reduceM K m _) ht
    (cong_trans K (cong_symm K (reduce_cong K m _)) hc)⟩

end Shield.LemmaU
