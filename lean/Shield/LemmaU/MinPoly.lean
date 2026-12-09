-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Ext3Inv

/-!
# 1, z, z^2 are independent over F for z outside F

z = z0 + z1 t + z2 t^2 with t^3 = a, and z^2 = s0 + s1 t + s2 t^2 where
s0 = z0^2 + 2a z1 z2, s1 = 2 z0 z1 + a z2^2, s2 = 2 z0 z2 + z1^2. The
determinant of 1, z, z^2 in these coordinates is D = z1 s2 - z2 s1 =
z1^3 - a z2^3, which a non-cube keeps nonzero unless z1 = z2 = 0
(`det_ne_zero`). Then c0 + c1 z + c2 z^2 = 0 forces c0 = c1 = c2 = 0
(`indep`). Every case ends in False or in a product with D cancelled.
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F) (a : F)

def dbl (x : F) : F := K.add x x

def sq0 (z : E3 F) : F := K.add (K.mul z.x0 z.x0) (dbl K (K.mul a (K.mul z.x1 z.x2)))
def sq1 (z : E3 F) : F := K.add (dbl K (K.mul z.x0 z.x1)) (K.mul a (K.mul z.x2 z.x2))
def sq2 (z : E3 F) : F := K.add (dbl K (K.mul z.x0 z.x2)) (K.mul z.x1 z.x1)

def det (z : E3 F) : F := sub K (cube K z.x1) (K.mul a (cube K z.x2))

namespace MinMirror

def Z (i : Nat) : Ex := .v i
def A : Ex := .v 3
def C (i : Nat) : Ex := .v (i + 4)
def twoE (x : Ex) : Ex := .add x x
def sE (x y : Ex) : Ex := .add x (.neg y)
def cE (y : Ex) : Ex := .mul y (.mul y y)
def s1 : Ex := .add (twoE (.mul (Z 0) (Z 1))) (.mul A (.mul (Z 2) (Z 2)))
def s2 : Ex := .add (twoE (.mul (Z 0) (Z 2))) (.mul (Z 1) (Z 1))
def detE : Ex := sE (cE (Z 1)) (.mul A (cE (Z 2)))
def e1 : Ex := .add (.mul (C 1) (Z 1)) (.mul (C 2) s1)
def e2 : Ex := .add (.mul (C 1) (Z 2)) (.mul (C 2) s2)

/-- D = z1 s2 - z2 s1, and D = z1^3 + a (-z2)^3. -/
def detForm : Bool := check detE (sE (.mul (Z 1) s2) (.mul (Z 2) s1))
def detCube : Bool := check detE (.add (cE (Z 1)) (.mul A (cE (.neg (Z 2)))))
/-- c2 D = z1 e2 - z2 e1. -/
def c2D : Bool := check (.mul (C 2) detE) (sE (.mul (Z 1) e2) (.mul (Z 2) e1))
/-- with c2 = 0: c1 D = s2 (c1 z1) - s1 (c1 z2). -/
def c1D : Bool := check (.mul (C 1) detE) (sE (.mul s2 (.mul (C 1) (Z 1))) (.mul s1 (.mul (C 1) (Z 2))))

theorem checks : detForm = true ∧ detCube = true ∧ c2D = true ∧ c1D = true := by decide

end MinMirror

open MinMirror

def envM (z : E3 F) (c0 c1 c2 : F) : Nat → F := fun n => [z.x0, z.x1, z.x2, a, c0, c1, c2].getD n K.zero

/-- A nonzero D: x D = 0 forces x = 0. -/
theorem cancel_det {d x : F} (hd : d ≠ K.zero) (h : K.mul x d = K.zero) : x = K.zero := by
  rw [← K.mul_one x, ← K.mul_inv d hd, ← K.mul_assoc, h, Fld.zero_mul]

theorem det_ne_zero (hcube : ∀ y : F, cube K y ≠ a) (z : E3 F)
    (hz : ¬ (z.x1 = K.zero ∧ z.x2 = K.zero)) : det K a z ≠ K.zero := by
  intro hD
  have dc := check_sound K (envM K a z K.zero K.zero K.zero) detE _ checks.2.1
  have hD' : K.add (cube K z.x1) (K.mul a (cube K (K.neg z.x2))) = K.zero := by
    rw [← hD]; exact dc.symm
  apply (fun h2 : K.neg z.x2 ≠ K.zero => no_root K a hcube _ _ h2 hD')
  intro hn2
  have h2 : z.x2 = K.zero := by rw [← Fld.neg_neg K z.x2, hn2, Fld.neg_zero]
  rw [hn2, cube_zero, Fld.mul_zero, K.add_zero] at hD'
  apply (fun h1 : z.x1 ≠ K.zero => cube_ne_zero K _ h1 hD')
  intro h1
  exact hz ⟨h1, h2⟩

/-- c0 + c1 z + c2 z^2 = 0, coordinate by coordinate, only for c = 0. -/
theorem indep (hcube : ∀ y : F, cube K y ≠ a) (z : E3 F) (hz : ¬ (z.x1 = K.zero ∧ z.x2 = K.zero))
    (c0 c1 c2 : F)
    (h0 : K.add (K.add c0 (K.mul c1 z.x0)) (K.mul c2 (sq0 K a z)) = K.zero)
    (h1 : K.add (K.mul c1 z.x1) (K.mul c2 (sq1 K a z)) = K.zero)
    (h2 : K.add (K.mul c1 z.x2) (K.mul c2 (sq2 K z)) = K.zero) :
    c0 = K.zero ∧ c1 = K.zero ∧ c2 = K.zero := by
  have hd := det_ne_zero K a hcube z hz
  let env := envM K a z c0 c1 c2
  have r2 := check_sound K env (.mul (C 2) detE) _ checks.2.2.1
  have hc2 : c2 = K.zero := by
    apply cancel_det K hd
    have : K.mul c2 (det K a z) = sub K (K.mul z.x1 (K.add (K.mul c1 z.x2) (K.mul c2 (sq2 K z))))
        (K.mul z.x2 (K.add (K.mul c1 z.x1) (K.mul c2 (sq1 K a z)))) := r2
    rw [this, h1, h2, Fld.mul_zero, Fld.mul_zero, sub, Fld.neg_zero, K.add_zero]
  rw [hc2, Fld.zero_mul, K.add_zero] at h1 h2 h0
  have r1 := check_sound K env (.mul (C 1) detE) _ checks.2.2.2
  have hc1 : c1 = K.zero := by
    apply cancel_det K hd
    have : K.mul c1 (det K a z) = sub K (K.mul (sq2 K z) (K.mul c1 z.x1))
        (K.mul (sq1 K a z) (K.mul c1 z.x2)) := r1
    rw [this, h1, h2, Fld.mul_zero, Fld.mul_zero, sub, Fld.neg_zero, K.add_zero]
  rw [hc1, Fld.zero_mul, K.add_zero] at h0
  exact ⟨h0, hc1, hc2⟩

end Shield.LemmaU
