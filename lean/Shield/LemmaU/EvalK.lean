-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.MinPoly

/-!
# Polynomials over F evaluated at a point of K

`evK z P` is P(z) for P over F and z in K = F[t]/(t^3 - a) (Horner order,
the coefficients embedded as c + 0 t + 0 t^2). It respects sums, products
and negation (`evK_add`, `evK_mul`, `evK_neg`) and equivalence of lists, so
congruent polynomials take one value at a root of the modulus
(`cong_evK`).
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F) (a : F)

/-- c as an element of K. -/
def emb (c : F) : E3 F := ⟨c, K.zero, K.zero⟩

theorem add3_eq (u v : E3 F) : add3 K a u v = ⟨K.add u.x0 v.x0, K.add u.x1 v.x1, K.add u.x2 v.x2⟩ :=
  ofR_toP K a ⟨K.add u.x0 v.x0, K.add u.x1 v.x1, K.add u.x2 v.x2⟩

theorem neg3_eq (u : E3 F) : neg3 K a u = ⟨K.neg u.x0, K.neg u.x1, K.neg u.x2⟩ :=
  ofR_toP K a ⟨K.neg u.x0, K.neg u.x1, K.neg u.x2⟩

/-- P(z), Horner order. -/
def evK (z : E3 F) : List F → E3 F
  | [] => zero3 K a
  | c :: p => add3 K a (emb K c) (mul3 K a z (evK z p))

/-- K as a field, named once. -/
abbrev KK (hcube : ∀ y : F, cube K y ≠ a) := ext3 K a hcube

theorem emb_add (x y : F) : add3 K a (emb K x) (emb K y) = emb K (K.add x y) := by
  rw [add3_eq]; simp only [emb, K.add_zero]

theorem emb_mul (x y : F) : mul3 K a (emb K x) (emb K y) = emb K (K.mul x y) := by
  rw [mul3_eq]; simp only [mulF, emb, Fld.mul_zero, Fld.zero_mul, K.add_zero]

theorem emb_neg (x : F) : neg3 K a (emb K x) = emb K (K.neg x) := by
  rw [neg3_eq]; simp only [emb, Fld.neg_zero]

theorem emb_zero : emb K K.zero = zero3 K a := (zero3_eq K a).symm

theorem evK_add (hcube : ∀ y : F, cube K y ≠ a) (z : E3 F) : ∀ p q : List F, evK K a z (addP K p q) = add3 K a (evK K a z p) (evK K a z q)
  | [], [] => by
    show zero3 K a = add3 K a (zero3 K a) (zero3 K a)
    rw [add3_zero]
  | [], d :: q => by
    show evK K a z (d :: q) = add3 K a (zero3 K a) (evK K a z (d :: q))
    rw [add3_comm, add3_zero]
  | c :: p, [] => by
    show evK K a z (c :: p) = add3 K a (evK K a z (c :: p)) (zero3 K a)
    rw [add3_zero]
  | c :: p, d :: q => by
    show add3 K a (emb K (K.add c d)) (mul3 K a z (evK K a z (addP K p q))) =
      add3 K a (add3 K a (emb K c) (mul3 K a z (evK K a z p))) (add3 K a (emb K d) (mul3 K a z (evK K a z q)))
    rw [evK_add hcube z p q, ← emb_add, mul3_add]
    let L := KK K a hcube
    exact Fld.add_add_add_comm L _ _ _ _

theorem evK_neg (hcube : ∀ y : F, cube K y ≠ a) (z : E3 F) : ∀ p : List F, evK K a z (negP K p) = neg3 K a (evK K a z p)
  | [] => by
    show zero3 K a = neg3 K a (zero3 K a)
    exact (Fld.neg_zero (KK K a hcube)).symm
  | c :: p => by
    show add3 K a (emb K (K.neg c)) (mul3 K a z (evK K a z (negP K p))) =
      neg3 K a (add3 K a (emb K c) (mul3 K a z (evK K a z p)))
    rw [evK_neg hcube z p, ← emb_neg]
    let L := KK K a hcube
    rw [show neg3 K a (add3 K a (emb K c) (mul3 K a z (evK K a z p))) =
      L.neg (L.add (emb K c) (L.mul z (evK K a z p))) from rfl, Fld.neg_add, ← Fld.mul_neg]
    rfl

theorem evK_smul (hcube : ∀ y : F, cube K y ≠ a) (z : E3 F) (c : F) : ∀ p : List F, evK K a z (smulP K c p) = mul3 K a (emb K c) (evK K a z p)
  | [] => by
    show zero3 K a = mul3 K a (emb K c) (zero3 K a)
    exact (Fld.mul_zero (KK K a hcube) _).symm
  | d :: p => by
    show add3 K a (emb K (K.mul c d)) (mul3 K a z (evK K a z (smulP K c p))) =
      mul3 K a (emb K c) (add3 K a (emb K d) (mul3 K a z (evK K a z p)))
    rw [evK_smul hcube z c p, ← emb_mul, mul3_add, ← mul3_assoc, ← mul3_assoc, mul3_comm K a (emb K c) z]

theorem evK_shift (z : E3 F) (p : List F) : evK K a z (shiftP K p) = mul3 K a z (evK K a z p) := by
  show add3 K a (emb K K.zero) (mul3 K a z (evK K a z p)) = _
  rw [emb_zero, add3_comm, add3_zero]

theorem evK_mul (hcube : ∀ y : F, cube K y ≠ a) (z : E3 F) : ∀ p q : List F, evK K a z (mulP K p q) = mul3 K a (evK K a z p) (evK K a z q)
  | [], q => by
    show zero3 K a = mul3 K a (zero3 K a) (evK K a z q)
    exact (Fld.zero_mul (KK K a hcube) _).symm
  | c :: p, q => by
    show evK K a z (addP K (smulP K c q) (shiftP K (mulP K p q))) =
      mul3 K a (add3 K a (emb K c) (mul3 K a z (evK K a z p))) (evK K a z q)
    rw [evK_add K a hcube, evK_smul K a hcube, evK_shift, evK_mul hcube z p q,
      mul3_comm K a (add3 K a (emb K c) (mul3 K a z (evK K a z p))) (evK K a z q), mul3_add]
    congr 1
    · exact mul3_comm K a _ _
    · rw [← mul3_assoc]; exact mul3_comm K a _ _

/-- Equivalent lists take one value. -/
theorem evK_eqv (hcube : ∀ y : F, cube K y ≠ a) (z : E3 F) : ∀ {p q : List F}, Eqv K p q → evK K a z p = evK K a z q
  | [], [], _ => rfl
  | [], d :: q, h => by
    have hd : d = K.zero := by have := h 0; simpa [c_cons_zero, c_nil] using this.symm
    have hq : Eqv K [] q := fun n => by have := h (n + 1); simpa [c_cons_succ] using this
    show zero3 K a = add3 K a (emb K d) (mul3 K a z (evK K a z q))
    rw [← evK_eqv hcube z hq, hd, emb_zero]
    show zero3 K a = add3 K a (zero3 K a) (mul3 K a z (zero3 K a))
    rw [add3_comm, add3_zero]; exact (Fld.mul_zero (KK K a hcube) _).symm
  | c :: p, [], h => by
    have hc : c = K.zero := by have := h 0; simpa [c_cons_zero, c_nil] using this
    have hp : Eqv K p [] := fun n => by have := h (n + 1); simpa [c_cons_succ] using this
    show add3 K a (emb K c) (mul3 K a z (evK K a z p)) = zero3 K a
    rw [evK_eqv hcube z hp, hc, emb_zero]
    show add3 K a (zero3 K a) (mul3 K a z (zero3 K a)) = zero3 K a
    rw [add3_comm, add3_zero]; exact Fld.mul_zero (KK K a hcube) _
  | c :: p, d :: q, h => by
    have hc : c = d := by have := h 0; simpa [c_cons_zero] using this
    have hp : Eqv K p q := fun n => by have := h (n + 1); simpa [c_cons_succ] using this
    show add3 K a (emb K c) (mul3 K a z (evK K a z p)) = add3 K a (emb K d) (mul3 K a z (evK K a z q))
    rw [hc, evK_eqv hcube z hp]

/-- At a root z of M, polynomials congruent modulo M take one value at z. -/
theorem cong_evK (hcube : ∀ y : F, cube K y ≠ a) (z : E3 F) {M p q : List F} (hM : evK K a z M = zero3 K a) (h : CongM K M p q) :
    evK K a z p = evK K a z q := by
  obtain ⟨Q, hQ⟩ := h
  have e := evK_eqv K a hcube z hQ
  rw [evK_add K a hcube, evK_neg K a hcube, evK_mul K a hcube, hM] at e
  let L := KK K a hcube
  have e' : L.add (evK K a z p) (L.neg (evK K a z q)) = L.zero := e.trans (Fld.mul_zero L _)
  exact Fld.eq_of_sub_eq_zero L e'

end Shield.LemmaU
