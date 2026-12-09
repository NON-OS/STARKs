-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Crt

/-!
# The cubic extension F[t]/(t^3 - a) as a commutative ring

An element is a triple (x0, x1, x2), the polynomial x0 + x1 t + x2 t^2.
Every operation is the polynomial operation on the lists, reduced modulo
X^3 - a (`reduceM`) and read back as a triple (`ofR`). Two congruent
polynomials read back to the same triple (`cong_unique`), so every ring law
is the law of polynomials (Ring.lean) taken through `ofR`. The inverse,
which needs a non-cube, is in Ext3Inv.lean.
-/

namespace Shield.LemmaU

/-- x0 + x1 t + x2 t^2. -/
structure E3 (F : Type) where
  x0 : F
  x1 : F
  x2 : F

variable {F : Type} (K : Fld F) (a : F)

/-- X^3 - a, as the low coefficients of a monic. -/
def cubic : List F := [K.neg a, K.zero, K.zero]

def toP (u : E3 F) : List F := [u.x0, u.x1, u.x2]

/-- p modulo X^3 - a, as a triple. -/
def ofR (p : List F) : E3 F :=
  let r := reduceM K (cubic K a) p
  ⟨c K r 0, c K r 1, c K r 2⟩

theorem length_cubic : (cubic K a).length = 3 := rfl

theorem length_toP (u : E3 F) : (toP u).length = 3 := rfl

theorem toP_ofR_eqv (p : List F) : Eqv K (toP (ofR K a p)) (reduceM K (cubic K a) p) := fun n => by
  have hl := length_reduceM K (cubic K a) p
  rw [length_cubic] at hl
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => rw [c_ge K _ (by simp [toP]), c_ge K _ (by omega)]

/-- A triple read back is congruent to the polynomial it came from. -/
theorem toP_ofR (p : List F) : CongM K (monic K (cubic K a)) (toP (ofR K a p)) p :=
  cong_trans K (cong_of_eqv K (toP_ofR_eqv K a p)) (cong_symm K (reduce_cong K _ p))

/-- Congruent polynomials read back to the same triple. -/
theorem ofR_congr {p q : List F} (h : CongM K (monic K (cubic K a)) p q) : ofR K a p = ofR K a q := by
  have hr := cong_trans K (cong_symm K (reduce_cong K _ p)) (cong_trans K h (reduce_cong K _ q))
  have he := cong_unique K (cubic K a) (length_reduceM K _ p) (length_reduceM K _ q) hr
  simp only [ofR, he 0, he 1, he 2]

theorem ofR_toP (u : E3 F) : ofR K a (toP u) = u := by
  have he := cong_unique K (cubic K a) (q := toP u) (length_reduceM K _ (toP u)) (Nat.le_refl 3)
    (cong_symm K (reduce_cong K _ (toP u)))
  cases u
  simp only [ofR, he 0, he 1, he 2]
  rfl

def add3 (u v : E3 F) : E3 F := ofR K a (addP K (toP u) (toP v))
def mul3 (u v : E3 F) : E3 F := ofR K a (mulP K (toP u) (toP v))
def neg3 (u : E3 F) : E3 F := ofR K a (negP K (toP u))
def zero3 : E3 F := ofR K a []
def one3 : E3 F := ofR K a [K.one]

local notation "M" => monic K (cubic K a)

theorem add3_assoc (u v w : E3 F) : add3 K a (add3 K a u v) w = add3 K a u (add3 K a v w) :=
  ofR_congr K a (cong_trans K (cong_add K (toP_ofR K a _) (cong_refl K _ _))
    (cong_trans K (cong_of_eqv K (addP_assoc K _ _ _))
      (cong_symm K (cong_add K (cong_refl K _ _) (toP_ofR K a _)))))

theorem add3_comm (u v : E3 F) : add3 K a u v = add3 K a v u :=
  ofR_congr K a (cong_of_eqv K (addP_comm K _ _))

theorem add3_zero (u : E3 F) : add3 K a u (zero3 K a) = u := by
  conv => rhs; rw [← ofR_toP K a u]
  exact ofR_congr K a (cong_trans K (cong_add K (cong_refl K _ _) (toP_ofR K a _))
    (cong_of_eqv K (addP_nil K _)))

theorem addP_negP (p : List F) : Eqv K (addP K p (negP K p)) [] := fun n => by
  rw [c_addP, c_negP, K.add_neg, c_nil]

theorem add3_neg (u : E3 F) : add3 K a u (neg3 K a u) = zero3 K a :=
  ofR_congr K a (cong_trans K (cong_add K (cong_refl K _ _) (toP_ofR K a _))
    (cong_of_eqv K (addP_negP K _)))

theorem mul3_assoc (u v w : E3 F) : mul3 K a (mul3 K a u v) w = mul3 K a u (mul3 K a v w) :=
  ofR_congr K a (cong_trans K (cong_mul_right K _ (toP_ofR K a _))
    (cong_trans K (cong_of_eqv K (mulP_assoc K _ _ _))
      (cong_symm K (cong_mul K _ (toP_ofR K a _)))))

theorem mul3_comm (u v : E3 F) : mul3 K a u v = mul3 K a v u :=
  ofR_congr K a (cong_of_eqv K (mulP_comm K _ _))

theorem smulP_one (p : List F) : Eqv K (smulP K K.one p) p := fun n => by
  rw [c_smulP, Fld.one_mul]

theorem mul3_one (u : E3 F) : mul3 K a u (one3 K a) = u := by
  conv => rhs; rw [← ofR_toP K a u]
  exact ofR_congr K a (cong_trans K (cong_mul K _ (toP_ofR K a _))
    (cong_of_eqv K (eqv_trans K (mulP_single_right K _ _) (smulP_one K _))))

theorem mul3_add (u v w : E3 F) : mul3 K a u (add3 K a v w) = add3 K a (mul3 K a u v) (mul3 K a u w) :=
  ofR_congr K a (cong_trans K (cong_mul K _ (toP_ofR K a _))
    (cong_trans K (cong_of_eqv K (mulP_addP_right K _ _ _))
      (cong_symm K (cong_add K (toP_ofR K a _) (toP_ofR K a _)))))

theorem zero3_eq : zero3 K a = ⟨K.zero, K.zero, K.zero⟩ := rfl

theorem one3_eq : one3 K a = ⟨K.one, K.zero, K.zero⟩ := by
  rw [one3, ← ofR_toP K a ⟨K.one, K.zero, K.zero⟩]
  exact ofR_congr K a (cong_of_eqv K fun n => by
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | n + 3 => rfl)

theorem zero3_ne_one3 : zero3 K a ≠ one3 K a := by
  rw [zero3_eq, one3_eq]
  intro h
  exact K.zero_ne_one (E3.mk.inj h).1

end Shield.LemmaU
