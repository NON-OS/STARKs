-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.CubicZ

/-!
# Residues modulo the cubic of z are values at z

For z outside F (a not a cube): every value in K is b0 + b1 z + b2 z^2
(`span`); a polynomial vanishing at z is 0 modulo the cubic (`vanish`);
one not vanishing at z is a unit modulo it (`unit_of_ne`); and the cubics
of two points with different cubics are coprime (`coprime_of_ne`).
-/

namespace Shield.LemmaU

open T CubMirror

variable {F : Type} (K : Fld F) (a : F)

namespace SpanMirror

def I : Ex := .v 5
def W (i : Nat) : Ex := .v (i + 6)
def sE (x y : Ex) : Ex := .add x (.neg y)
def dblE (x : Ex) : Ex := .add x x
def s0 : Ex := .add (.mul zt.a zt.a) (dblE (.mul A (.mul zt.b zt.c)))
def s1 : Ex := .add (dblE (.mul zt.a zt.b)) (.mul A (.mul zt.c zt.c))
def s2 : Ex := .add (dblE (.mul zt.a zt.c)) (.mul zt.b zt.b)
def detE : Ex := sE (cE zt.b) (.mul A (cE zt.c))
def b2 : Ex := .mul (sE (.mul zt.b (W 2)) (.mul zt.c (W 1))) I
def b1 : Ex := .mul (sE (.mul s2 (W 1)) (.mul s1 (W 2))) I
def b0 : Ex := sE (sE (W 0) (.mul b1 zt.a)) (.mul b2 s0)
def C (i : Nat) : Ex := .v (i + 6)

theorem spanCheck :
    checkT (evT A zt [b0, b1, b2]) ⟨W 0, .mul (W 1) (.mul detE I), .mul (W 2) (.mul detE I)⟩ = true := by
  decide

/-- The coordinates of c0 + c1 z + c2 z^2, as `indep` takes them. -/
theorem coordCheck : checkT (evT A zt [C 0, C 1, C 2])
    ⟨.add (.add (C 0) (.mul (C 1) zt.a)) (.mul (C 2) s0), .add (.mul (C 1) zt.b) (.mul (C 2) s1),
      .add (.mul (C 1) zt.c) (.mul (C 2) s2)⟩ = true := by decide

end SpanMirror

open SpanMirror

def envS (z w : E3 F) (i : F) : Nat → F := fun n => [z.x0, z.x1, z.x2, a, K.zero, i, w.x0, w.x1, w.x2].getD n K.zero

theorem span (hcube : ∀ y : F, cube K y ≠ a) (z : E3 F) (hz : ¬ (z.x1 = K.zero ∧ z.x2 = K.zero)) (w : E3 F) :
    ∃ b : List F, b.length = 3 ∧ evK K a z b = w := by
  have hd := det_ne_zero K a hcube z hz
  let env := envS K a z w (K.inv (det K a z))
  refine ⟨[den K env b0, den K env b1, den K env b2], rfl, ?_⟩
  have h := checkT_sound K env _ _ spanCheck
  rw [denT_evT K a env A rfl zt] at h
  have h' : evK K a z [den K env b0, den K env b1, den K env b2] =
      denT K env ⟨W 0, .mul (W 1) (.mul detE I), .mul (W 2) (.mul detE I)⟩ := h
  rw [h']
  show (⟨w.x0, K.mul w.x1 (K.mul (det K a z) (K.inv (det K a z))),
    K.mul w.x2 (K.mul (det K a z) (K.inv (det K a z)))⟩ : E3 F) = w
  rw [K.mul_inv _ hd, K.mul_one, K.mul_one]

theorem vanish (hcube : ∀ y : F, cube K y ≠ a) (z : E3 F) (hz : ¬ (z.x1 = K.zero ∧ z.x2 = K.zero)) (P : List F)
    (h : evK K a z P = zero3 K a) : CongM K (monic K (mz K a z)) P [] := by
  let r := reduceM K (mz K a z) P
  have hc := reduce_cong K (mz K a z) P
  have hl : r.length ≤ 3 := length_reduceM K (mz K a z) P
  have hr : evK K a z r = zero3 K a := (cong_evK K a hcube z (mz_root K a z) hc).symm.trans h
  let r3 := [c K r 0, c K r 1, c K r 2]
  have he : Eqv K r r3 := fun n => by
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | n + 3 => rw [c_ge K r (by omega), c_ge K r3 (by simp [r3])]
  have h3 : evK K a z r3 = zero3 K a := (evK_eqv K a hcube z he).symm.trans hr
  let env := envS K a z ⟨c K r 0, c K r 1, c K r 2⟩ K.zero
  have hco := checkT_sound K env _ _ coordCheck
  rw [denT_evT K a env A rfl zt] at hco
  have hco' : evK K a z r3 = denT K env ⟨.add (.add (C 0) (.mul (C 1) zt.a)) (.mul (C 2) s0),
      .add (.mul (C 1) zt.b) (.mul (C 2) s1), .add (.mul (C 1) zt.c) (.mul (C 2) s2)⟩ := hco
  have hz3 := hco'.symm.trans h3
  rw [zero3_eq] at hz3
  obtain ⟨e0, e1, e2⟩ := (E3.mk.injEq _ _ _ _ _ _).mp hz3
  obtain ⟨h0, h1, h2⟩ := indep K a hcube z hz _ _ _ e0 e1 e2
  refine cong_trans K hc (cong_of_eqv K fun n => ?_)
  rw [he n, c_nil]
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | n + 3 => rfl

theorem cong_of_zero {M X Y : List F} (h : CongM K M (addP K X (negP K Y)) []) : CongM K M X Y :=
  div_eqv K (fun n => by rw [c_addP, c_negP, c_nil, Fld.neg_zero, K.add_zero]) h

theorem evK_one (hcube : ∀ y : F, cube K y ≠ a) (z : E3 F) : evK K a z [K.one] = one3 K a := by
  show add3 K a (emb K K.one) (mul3 K a z (zero3 K a)) = one3 K a
  rw [show mul3 K a z (zero3 K a) = zero3 K a from Fld.mul_zero (KK K a hcube) z, add3_zero, one3_eq]
  rfl

/-- A polynomial not vanishing at z is a unit modulo the cubic of z. -/
theorem unit_of_ne (hcube : ∀ y : F, cube K y ≠ a) (z : E3 F) (hz : ¬ (z.x1 = K.zero ∧ z.x2 = K.zero))
    (P : List F) (hP : evK K a z P ≠ zero3 K a) : Unit K (monic K (mz K a z)) P := by
  let L := KK K a hcube
  obtain ⟨B, _, hB⟩ := span K a hcube z hz (L.inv (evK K a z P))
  refine ⟨B, cong_of_zero K (vanish K a hcube z hz _ ?_)⟩
  rw [evK_add K a hcube, evK_neg K a hcube, evK_mul K a hcube, hB, evK_one K a hcube]
  show L.add (L.mul (L.inv (evK K a z P)) (evK K a z P)) (L.neg L.one) = L.zero
  rw [L.mul_comm, L.mul_inv _ hP, L.add_neg]

/-- Points with different cubics have coprime cubics. -/
theorem coprime_of_ne (hcube : ∀ y : F, cube K y ≠ a) (z w : E3 F) (hz : ¬ (z.x1 = K.zero ∧ z.x2 = K.zero))
    (hne : mz K a z ≠ mz K a w) : Unit K (monic K (mz K a z)) (monic K (mz K a w)) := by
  apply unit_of_ne K a hcube z hz
  intro h0
  have hw := vanish K a hcube z hz _ h0
  have hzz := vanish K a hcube z hz _ (mz_root K a z)
  have hd := cong_trans K hw (cong_symm K hzz)
  have hd3 : CongM K (monic K (mz K a z)) (mz K a w) (mz K a z) := by
    refine div_eqv K (fun n => ?_) hd
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => show K.add K.one (K.neg K.one) = K.zero; exact K.add_neg _
    | n + 4 => rfl
  have he := cong_unique K (mz K a z) (p := mz K a w) (q := mz K a z) (Nat.le_refl 3) (Nat.le_refl 3) hd3
  apply hne
  have e0 := he 0
  have e1 := he 1
  have e2 := he 2
  simp only [mz, c_cons_zero, c_cons_succ] at e0 e1 e2
  simp only [mz, e0, e1, e2]

/-- Residues modulo the cubic of z are values at z. -/
theorem cong_iff_value (hcube : ∀ y : F, cube K y ≠ a) (z : E3 F) (hz : ¬ (z.x1 = K.zero ∧ z.x2 = K.zero))
    (P Q : List F) : CongM K (monic K (mz K a z)) P Q ↔ evK K a z P = evK K a z Q := by
  constructor
  · exact cong_evK K a hcube z (mz_root K a z)
  · intro h
    apply cong_of_zero K (vanish K a hcube z hz _ _)
    rw [evK_add K a hcube, evK_neg K a hcube, h]
    exact add3_neg K a _

end Shield.LemmaU
