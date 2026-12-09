-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Eval

/-!
# Step 7: the FRI mask

Layer 0 of FRI is D + G, with D the DEEP polynomial (at most n
coefficients for an honest prover) and G the mask, n uniform coefficients.
`mask_translate` (7a): G -> D + G is a bijection of the lists of n
coefficients, with inverse G' -> G' - D, so D + G is uniform whatever D
is. `mask_eval` (7b): (D + G)(x) = D(x) + G(x) at every point, so the
values of G opened at the queries are fixed by layer 0 and D there. Both
over any field.
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F)

/-- Two lists of one length with every coefficient equal are equal. -/
theorem eq_of_eqv : ∀ {p q : List F}, p.length = q.length → Eqv K p q → p = q
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | x :: p, y :: q, hl, h => by
    have hx : x = y := h 0
    have hp : Eqv K p q := fun n => h (n + 1)
    rw [hx, eq_of_eqv (Nat.succ.inj hl) hp]

theorem length_negP (p : List F) : (negP K p).length = p.length := List.length_map p K.neg

/-- 7a: G -> D + G is a bijection of the lists of n coefficients onto
themselves, and G' -> G' - D is its inverse. -/
theorem mask_translate (n : Nat) (D : List F) (hD : D.length ≤ n) :
    (∀ G : List F, G.length = n → (addP K D G).length = n ∧ addP K (addP K D G) (negP K D) = G) ∧
    (∀ G' : List F, G'.length = n → (addP K G' (negP K D)).length = n ∧ addP K D (addP K G' (negP K D)) = G') := by
  constructor
  · intro G hG
    have hl : (addP K D G).length = n := by rw [length_addP]; omega
    refine ⟨hl, eq_of_eqv K (by rw [length_addP, length_negP, hl]; omega) fun k => ?_⟩
    rw [c_addP, c_addP, c_negP, K.add_comm (c K D k), K.add_assoc, K.add_neg, K.add_zero]
  · intro G' hG'
    have hl : (addP K G' (negP K D)).length = n := by rw [length_addP, length_negP]; omega
    refine ⟨hl, eq_of_eqv K (by rw [length_addP, hl]; omega) fun k => ?_⟩
    rw [c_addP, c_addP, c_negP, K.add_comm (c K G' k), ← K.add_assoc, K.add_neg, Fld.zero_add]

/-- 7b: evaluation is additive, so layer 0 at x is D(x) + G(x). -/
theorem mask_eval (x : F) : ∀ D G : List F, evalP K x (addP K D G) = K.add (evalP K x D) (evalP K x G)
  | [], [] => by simp only [addP, evalP, K.add_zero]
  | [], _ :: _ => by simp only [addP, evalP, Fld.zero_add]
  | _ :: _, [] => by simp only [addP, evalP, K.add_zero]
  | d :: D, g :: G => by
    simp only [addP, evalP]
    rw [mask_eval x D G, K.mul_add]
    exact Fld.add_add_add_comm K _ _ _ _

end Shield.LemmaU
