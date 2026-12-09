-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Ext3
import Shield.LemmaU.RingCheck

/-!
# The product of the cubic extension, coordinate by coordinate

`mul3_eq`: (x0 + x1 t + x2 t^2)(y0 + y1 t + y2 t^2) modulo t^3 - a is
mulF. The congruence is shown by its quotient q0 + q1 X, each coefficient
checked by `check_sound` on an expression that mirrors the goal.
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F) (a : F)

/-- The product, coordinate by coordinate, with t^3 = a. -/
def mulF (u v : E3 F) : E3 F :=
  ⟨K.add (K.mul u.x0 v.x0) (K.mul a (K.add (K.mul u.x1 v.x2) (K.mul u.x2 v.x1))),
   K.add (K.add (K.mul u.x0 v.x1) (K.mul u.x1 v.x0)) (K.mul a (K.mul u.x2 v.x2)),
   K.add (K.add (K.mul u.x0 v.x2) (K.mul u.x1 v.x1)) (K.mul u.x2 v.x0)⟩

namespace MulMirror

/-- Variables: 0 1 2 the first triple, 3 4 5 the second, 6 for a. -/
def X (i : Nat) : Ex := .v i
def Y (i : Nat) : Ex := .v (i + 3)
def A : Ex := .v 6

def cl (l : List Ex) (k : Nat) : Ex := l.getD k .z

def R : List Ex :=
  [.add (.mul (X 0) (Y 0)) (.mul A (.add (.mul (X 1) (Y 2)) (.mul (X 2) (Y 1)))),
   .add (.add (.mul (X 0) (Y 1)) (.mul (X 1) (Y 0))) (.mul A (.mul (X 2) (Y 2))),
   .add (.add (.mul (X 0) (Y 2)) (.mul (X 1) (Y 1))) (.mul (X 2) (Y 0))]

def Q : List Ex := [.add (.mul (X 1) (Y 2)) (.mul (X 2) (Y 1)), .mul (X 2) (Y 2)]

def Mc : List Ex := [.neg A, .z, .z, .o]

def Yl : List Ex := [Y 0, Y 1, Y 2]

/-- Coefficient n of (x0 + x1 X + x2 X^2) Y - R, as simp leaves it. -/
def lhs (n : Nat) : Ex :=
  let t : Ex := match n with
    | 0 => .z
    | 1 => .add (.mul (X 1) (cl Yl 0)) .z
    | n + 2 => .add (.mul (X 1) (cl Yl (n + 1))) (.add (.mul (X 2) (cl Yl n)) .z)
  .add (.add (.mul (X 0) (cl Yl n)) t) (.neg (cl R n))

/-- Coefficient n of (q0 + q1 X)(X^3 - a), as simp leaves it. -/
def rhs (n : Nat) : Ex :=
  let t : Ex := match n with
    | 0 => .z
    | n + 1 => .add (.mul (cl Q 1) (cl Mc n)) .z
  .add (.mul (cl Q 0) (cl Mc n)) t

theorem checks : ∀ n ∈ [0, 1, 2, 3, 4, 5], check (lhs n) (rhs n) = true := by decide

end MulMirror

open MulMirror in
theorem mul3_eq (u v : E3 F) : mul3 K a u v = mulF K a u v := by
  let env : Nat → F := fun i => [u.x0, u.x1, u.x2, v.x0, v.x1, v.x2, a].getD i K.zero
  rw [← ofR_toP K a (mulF K a u v)]
  refine ofR_congr K a ⟨[K.add (K.mul u.x1 v.x2) (K.mul u.x2 v.x1), K.mul u.x2 v.x2], fun n => ?_⟩
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    simp only [toP, mulF, mulP, c_addP, c_smulP, c_shiftP_succ, c_shiftP_zero, c_nil, c_negP, monic, cubic]
    first
    | exact check_sound K env (lhs 0) (rhs 0) (checks 0 (by decide))
    | exact check_sound K env (lhs 1) (rhs 1) (checks 1 (by decide))
    | exact check_sound K env (lhs 2) (rhs 2) (checks 2 (by decide))
    | exact check_sound K env (lhs 3) (rhs 3) (checks 3 (by decide))
    | exact check_sound K env (lhs 4) (rhs 4) (checks 4 (by decide))
    | exact check_sound K env (lhs 5) (rhs 5) (checks 5 (by decide))
  | n + 6 =>
    have h1 : (addP K (mulP K (toP u) (toP v)) (negP K (toP (mulF K a u v)))).length ≤ n + 6 := by
      rw [length_addP]
      have := length_mulP K (toP u) (toP v)
      simp only [negP, List.length_map, length_toP] at this ⊢
      omega
    have h2 : (mulP K [K.add (K.mul u.x1 v.x2) (K.mul u.x2 v.x1), K.mul u.x2 v.x2]
        (monic K (cubic K a))).length ≤ n + 6 := by
      have := length_mulP K [K.add (K.mul u.x1 v.x2) (K.mul u.x2 v.x1), K.mul u.x2 v.x2] (monic K (cubic K a))
      simp only [length_monic, length_cubic, List.length_cons, List.length_nil] at this
      omega
    rw [c_ge K _ h1, c_ge K _ h2]

end Shield.LemmaU
