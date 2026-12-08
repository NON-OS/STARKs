-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Crt

/-!
# Values as residues modulo X - x

The residue of P modulo X - x is the constant P(x) (`cong_eval`), so a
residue modulo a linear factor is a value. A polynomial with no root at x
is a unit modulo X - x (`unit_of_eval`); in particular X - y is, for y
other than x, so distinct points give coprime linear factors.
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F)

/-- P(x), Horner order. -/
def evalP (x : F) : List F → F
  | [] => K.zero
  | a :: p => K.add a (K.mul x (evalP x p))

/-- X - x. -/
def linear (x : F) : List F := monic K [K.neg x]

theorem cong_eval (x : F) : ∀ p : List F, CongM K (linear K x) p [evalP K x p]
  | [] => div_eqv K (fun n => by
      cases n with
      | zero => simp [c_nil, c_addP, c_negP, c_cons_zero, evalP, Fld.neg_zero, K.add_zero]
      | succ n => simp [c_nil, c_addP, c_negP, c_cons_succ, Fld.neg_zero, K.add_zero]) (div_nil K _)
  | a :: p => by
    refine cong_trans K (cong_cons K a (cong_eval x p)) ?_
    refine div_eqv K (fun n => ?_) (div_smul K (evalP K x p) (linear K x))
    simp only [linear, monic, List.cons_append, List.nil_append, evalP]
    cases n with
    | zero =>
      simp only [c_smulP, c_addP, c_negP, c_cons_zero, Fld.add_neg_add, Fld.mul_neg, K.mul_comm]
    | succ n =>
      cases n with
      | zero => simp only [c_smulP, c_addP, c_negP, c_cons_succ, c_cons_zero, c_nil, K.mul_one,
          Fld.neg_zero, K.add_zero]
      | succ n => simp only [c_smulP, c_addP, c_negP, c_cons_succ, c_nil, Fld.mul_zero,
          Fld.neg_zero, K.add_zero]

/-- A residue modulo X - x of length at most one is the value at x. -/
theorem value_iff (x v : F) (p : List F) : CongM K (linear K x) p [v] ↔ evalP K x p = v := by
  constructor
  · intro h
    have e := cong_unique K [K.neg x] (by simp) (by simp)
      (cong_trans K (cong_symm K (cong_eval K x p)) h) 0
    simpa [c_cons_zero] using e
  · intro h
    rw [← h]
    exact cong_eval K x p

theorem unit_of_eval {x : F} {N : List F} (h : evalP K x N ≠ K.zero) : Unit K (linear K x) N := by
  refine ⟨[K.inv (evalP K x N)], cong_trans K (cong_mul K _ (cong_eval K x N)) (cong_of_eqv K ?_)⟩
  refine eqv_trans K (mulP_single_left K _ _) (fun n => ?_)
  cases n with
  | zero => simp only [c_smulP, c_cons_zero]; rw [K.mul_comm]; exact K.mul_inv _ h
  | succ n => simp only [c_smulP, c_cons_succ, c_nil, Fld.mul_zero]

theorem eval_linear (x y : F) : evalP K x (linear K y) = K.add (K.neg y) x := by
  simp only [linear, monic, List.cons_append, List.nil_append, evalP, Fld.mul_zero, K.add_zero,
    K.mul_one]

/-- Distinct points give coprime linear factors. -/
theorem unit_linear {x y : F} (h : x ≠ y) : Unit K (linear K x) (linear K y) := by
  refine unit_of_eval K fun e => h ?_
  rw [eval_linear, K.add_comm] at e
  exact K.eq_of_sub_eq_zero e

end Shield.LemmaU
