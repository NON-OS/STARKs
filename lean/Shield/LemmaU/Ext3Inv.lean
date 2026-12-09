-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Ext3Mul

/-!
# The cubic extension is a field when a is not a cube

u = x0 + x1 t + x2 t^2 times adj(u) is its norm N(u) (`mul_adj`). If a has
no cube root in F, N(u) = 0 only at u = 0 (`norm_ne_zero`): with x2 ≠ 0,
w = x1 u - x2 t u has no t^2 term and w0^3 + a w1^3 = (x1^3 - a x2^3) N(u),
so a cube root of a appears unless w = 0, and then x1^3 = a x2^3 gives one;
with x2 = 0, N(u) = x0^3 + a x1^3 does the same. No step decides an
equality in F: every case ends in False. The inverse is adj(u) N(u)^-1,
and `ext3` is the field.
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F) (a : F)

def cube (y : F) : F := K.mul y (K.mul y y)

def sub (x y : F) : F := K.add x (K.neg y)

def norm3 (u : E3 F) : F :=
  let t := K.mul a (K.mul u.x0 (K.mul u.x1 u.x2))
  sub K (K.add (cube K u.x0) (K.add (K.mul a (cube K u.x1)) (K.mul (K.mul a a) (cube K u.x2))))
    (K.add t (K.add t t))

def adj3 (u : E3 F) : E3 F :=
  ⟨sub K (K.mul u.x0 u.x0) (K.mul a (K.mul u.x1 u.x2)),
   sub K (K.mul a (K.mul u.x2 u.x2)) (K.mul u.x0 u.x1),
   sub K (K.mul u.x1 u.x1) (K.mul u.x0 u.x2)⟩

namespace InvMirror

def X (i : Nat) : Ex := .v i
def A : Ex := .v 3
def I : Ex := .v 4
def sE (x y : Ex) : Ex := .add x (.neg y)
def cE (y : Ex) : Ex := .mul y (.mul y y)

def normE : Ex :=
  let t := Ex.mul A (.mul (X 0) (.mul (X 1) (X 2)))
  sE (.add (cE (X 0)) (.add (.mul A (cE (X 1))) (.mul (.mul A A) (cE (X 2))))) (.add t (.add t t))

def adj0 : Ex := sE (.mul (X 0) (X 0)) (.mul A (.mul (X 1) (X 2)))
def adj1 : Ex := sE (.mul A (.mul (X 2) (X 2))) (.mul (X 0) (X 1))
def adj2 : Ex := sE (.mul (X 1) (X 1)) (.mul (X 0) (X 2))

def prod0 : Ex := .add (.mul (X 0) adj0) (.mul A (.add (.mul (X 1) adj2) (.mul (X 2) adj1)))
def prod1 : Ex := .add (.add (.mul (X 0) adj1) (.mul (X 1) adj0)) (.mul A (.mul (X 2) adj2))
def prod2 : Ex := .add (.add (.mul (X 0) adj2) (.mul (X 1) adj1)) (.mul (X 2) adj0)

def w0 : Ex := sE (.mul (X 0) (X 1)) (.mul A (.mul (X 2) (X 2)))
def w1 : Ex := sE (.mul (X 1) (X 1)) (.mul (X 0) (X 2))

/-- w0^3 + a w1^3 = (x1^3 - a x2^3) N. -/
def deg6 : Bool := check (.add (cE w0) (.mul A (cE w1))) (.mul (sE (cE (X 1)) (.mul A (cE (X 2)))) normE)

/-- x1 w1 + x2 w0 = x1^3 + a (-x2)^3. -/
def lin : Bool := check (.add (.mul (X 1) w1) (.mul (X 2) w0)) (.add (cE (X 1)) (.mul A (cE (.neg (X 2)))))

/-- N = x0^3 + a x1^3 + x2 g. -/
def split2 : Bool :=
  let t := Ex.mul A (.mul (X 0) (X 1))
  check normE (.add (.add (cE (X 0)) (.mul A (cE (X 1))))
    (.mul (X 2) (sE (.mul (.mul A A) (.mul (X 2) (X 2))) (.add t (.add t t)))))

/-- a (t i)^3 = (a t^3) i^3, and (-s^3) i^3 = (-(s i))^3, with s = x0, t = x1, i = I. -/
def root1 : Bool := check (.mul A (cE (.mul (X 1) I))) (.mul (.mul A (cE (X 1))) (cE I))
def root2 : Bool := check (.mul (.neg (cE (X 0))) (cE I)) (cE (.neg (.mul (X 0) I)))
def cubeMul : Bool := check (cE (.mul (X 0) I)) (.mul (cE (X 0)) (cE I))

theorem checks : check prod0 normE = true ∧ check prod1 .z = true ∧ check prod2 .z = true ∧
    deg6 = true ∧ lin = true ∧ split2 = true ∧ root1 = true ∧ root2 = true ∧ cubeMul = true := by
  decide

end InvMirror

open InvMirror

/-- The environment of the checks: x0, x1, x2, a, and one more value. -/
def envI (x0 x1 x2 i : F) : Nat → F := fun n => [x0, x1, x2, a, i].getD n K.zero

theorem mul_adj (u : E3 F) : mulF K a u (adj3 K a u) = ⟨norm3 K a u, K.zero, K.zero⟩ := by
  have h0 := check_sound K (envI K a u.x0 u.x1 u.x2 K.zero) prod0 normE checks.1
  have h1 := check_sound K (envI K a u.x0 u.x1 u.x2 K.zero) prod1 .z checks.2.1
  have h2 := check_sound K (envI K a u.x0 u.x1 u.x2 K.zero) prod2 .z checks.2.2.1
  simp only [mulF, adj3, norm3]
  exact congrArg₃ E3.mk h0 h1 h2
where
  congrArg₃ {α β : Type} (f : α → α → α → β) {a a' b b' c c' : α}
      (ha : a = a') (hb : b = b') (hc : c = c') : f a b c = f a' b' c' := by
    subst ha; subst hb; subst hc; rfl

theorem eq_neg_of_add {x y : F} (h : K.add x y = K.zero) : y = K.neg x :=
  K.add_left_cancel (h.trans (K.add_neg x).symm)

theorem cube_zero : cube K K.zero = K.zero := by simp only [cube, Fld.mul_zero]

theorem cube_one : cube K K.one = K.one := by simp only [cube, K.mul_one]

/-- With a not a cube, s^3 + a t^3 = 0 forces t = 0. -/
theorem no_root (hcube : ∀ y : F, cube K y ≠ a) (s t : F) (ht : t ≠ K.zero)
    (h : K.add (cube K s) (K.mul a (cube K t)) = K.zero) : False := by
  apply hcube (K.neg (K.mul s (K.inv t)))
  have hti := K.mul_inv t ht
  have r1 := check_sound K (envI K a s t K.zero (K.inv t)) (.mul A (cE (.mul (X 1) I)))
    (.mul (.mul A (cE (X 1))) (cE I)) checks.2.2.2.2.2.2.1
  have r2 := check_sound K (envI K a s t K.zero (K.inv t)) (.mul (.neg (cE (X 0))) (cE I))
    (cE (.neg (.mul (X 0) I))) checks.2.2.2.2.2.2.2.1
  have e1 : a = K.mul a (cube K (K.mul t (K.inv t))) := by rw [hti, cube_one, K.mul_one]
  rw [e1]
  refine (r1.trans ?_).trans r2 |>.symm
  show K.mul (K.mul a (cube K t)) (cube K (K.inv t)) = K.mul (K.neg (cube K s)) (cube K (K.inv t))
  rw [← eq_neg_of_add K h]

/-- A nonzero y has a nonzero cube. -/
theorem cube_ne_zero (y : F) (hy : y ≠ K.zero) (h : cube K y = K.zero) : False := by
  have hyi := K.mul_inv y hy
  have r := check_sound K (envI K K.zero y K.zero K.zero (K.inv y)) (cE (.mul (X 0) I)) (.mul (cE (X 0)) (cE I))
    checks.2.2.2.2.2.2.2.2
  apply K.zero_ne_one
  calc K.zero = K.mul (cube K y) (cube K (K.inv y)) := by rw [h, Fld.zero_mul]
    _ = cube K (K.mul y (K.inv y)) := r.symm
    _ = K.one := by rw [hyi, cube_one]

theorem neg_ne_zero {x : F} (hx : x ≠ K.zero) : K.neg x ≠ K.zero := fun h =>
  hx (by rw [← Fld.neg_neg K x, h, Fld.neg_zero])

/-- With a not a cube, the norm vanishes only at zero. -/
theorem norm_ne_zero (hcube : ∀ y : F, cube K y ≠ a) (x0 x1 x2 : F)
    (hu : (⟨x0, x1, x2⟩ : E3 F) ≠ ⟨K.zero, K.zero, K.zero⟩) : norm3 K a ⟨x0, x1, x2⟩ ≠ K.zero := by
  intro hN
  let env := envI K a x0 x1 x2 K.zero
  have d6 := check_sound K env (.add (cE w0) (.mul A (cE w1)))
    (.mul (sE (cE (X 1)) (.mul A (cE (X 2)))) normE) checks.2.2.2.1
  have li := check_sound K env (.add (.mul (X 1) w1) (.mul (X 2) w0))
    (.add (cE (X 1)) (.mul A (cE (.neg (X 2))))) checks.2.2.2.2.1
  have sp := check_sound K env normE _ checks.2.2.2.2.2.1
  change K.add (cube K (den K env w0)) (K.mul a (cube K (den K env w1))) = K.mul _ (norm3 K a ⟨x0, x1, x2⟩) at d6
  rw [hN, Fld.mul_zero] at d6
  change norm3 K a ⟨x0, x1, x2⟩ = _ at sp
  -- x2 is not nonzero
  have hx2 : ¬ (x2 ≠ K.zero) := fun h2 => by
    apply (fun hw : den K env w1 ≠ K.zero => no_root K a hcube _ _ hw d6)
    intro hw1
    rw [hw1, cube_zero, Fld.mul_zero, K.add_zero] at d6
    apply (fun hw : den K env w0 ≠ K.zero => cube_ne_zero K _ hw d6)
    intro hw0
    apply no_root K a hcube x1 (K.neg x2) (neg_ne_zero K h2)
    have li' : K.add (K.mul x1 (den K env w1)) (K.mul x2 (den K env w0)) =
        K.add (cube K x1) (K.mul a (cube K (K.neg x2))) := li
    rw [← li', hw1, hw0, Fld.mul_zero, Fld.mul_zero, K.add_zero]
  apply hx2
  intro h2
  rw [hN] at sp
  have hN2 : K.add (cube K x0) (K.mul a (cube K x1)) = K.zero := by
    have := sp.symm
    change K.add (K.add (cube K x0) (K.mul a (cube K x1))) (K.mul x2 _) = K.zero at this
    rwa [h2, Fld.zero_mul, K.add_zero] at this
  apply (fun h1 : x1 ≠ K.zero => no_root K a hcube x0 x1 h1 hN2)
  intro h1
  rw [h1, cube_zero, Fld.mul_zero, K.add_zero] at hN2
  apply (fun h0 : x0 ≠ K.zero => cube_ne_zero K x0 h0 hN2)
  intro h0
  exact hu (by rw [h0, h1, h2])

/-- adj(u) N(u)^-1; at u = 0 it is 0, as adj(0) is. -/
def inv3 (u : E3 F) : E3 F := mul3 K a (adj3 K a u) ⟨K.inv (norm3 K a u), K.zero, K.zero⟩

theorem mul_inv3 (hcube : ∀ y : F, cube K y ≠ a) (u : E3 F) (hu : u ≠ zero3 K a) :
    mul3 K a u (inv3 K a u) = one3 K a := by
  have hN : norm3 K a u ≠ K.zero := by
    cases u with
    | mk x0 x1 x2 => exact norm_ne_zero K a hcube x0 x1 x2 (by rw [← zero3_eq K a]; exact hu)
  rw [inv3, ← mul3_assoc, mul3_eq K a u, mul_adj, mul3_eq, one3_eq]
  simp only [mulF, Fld.mul_zero, Fld.zero_mul, K.add_zero, K.mul_inv _ hN]

/-- F[t]/(t^3 - a) is a field when a is not a cube in F. -/
def ext3 (hcube : ∀ y : F, cube K y ≠ a) : Fld (E3 F) where
  zero := zero3 K a
  one := one3 K a
  add := add3 K a
  mul := mul3 K a
  neg := neg3 K a
  inv := inv3 K a
  add_assoc := add3_assoc K a
  add_comm := add3_comm K a
  add_zero := add3_zero K a
  add_neg := add3_neg K a
  mul_assoc := mul3_assoc K a
  mul_comm := mul3_comm K a
  mul_one := mul3_one K a
  mul_add := mul3_add K a
  mul_inv := mul_inv3 K a hcube
  zero_ne_one := zero3_ne_one3 K a

end Shield.LemmaU
