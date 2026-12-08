-- NONOS Operating System (AGPL-3.0-or-later)

/-!
# A field, as a hypothesis

Lemma U (docs/04 section 4.1) is a statement over F_p and its cubic
extension. Core Lean has no field class, so a field is a structure of
operations and the laws they obey, taken as a hypothesis by every theorem
that needs it: nothing here is an axiom. One structure serves the
reduction step and the CRT step alike; the same `Fld` instance stands for
F_p, or for any field with the laws.
-/

namespace Shield.LemmaU

structure Fld (F : Type) where
  zero : F
  one : F
  add : F → F → F
  mul : F → F → F
  neg : F → F
  inv : F → F
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

namespace Fld

variable {F : Type} (K : Fld F)

theorem zero_add (a : F) : K.add K.zero a = a := by rw [K.add_comm, K.add_zero]

theorem add_mul (a b c : F) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.mul_add, K.mul_comm c a, K.mul_comm c b]

theorem add_left_cancel {a b c : F} (h : K.add a b = K.add a c) : b = c := by
  have e := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_comm (K.neg a) a, K.add_neg, K.zero_add, K.zero_add] at e
  exact e

theorem mul_zero (a : F) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.mul_add, K.add_zero, K.add_zero]
  exact K.add_left_cancel h

theorem zero_mul (a : F) : K.mul K.zero a = K.zero := by rw [K.mul_comm, K.mul_zero]

theorem one_mul (a : F) : K.mul K.one a = a := by rw [K.mul_comm, K.mul_one]

/-- Subtraction. -/
def sub (a b : F) : F := K.add a (K.neg b)

theorem sub_self (a : F) : K.sub a a = K.zero := K.add_neg a

theorem eq_of_sub_eq_zero {a b : F} (h : K.sub a b = K.zero) : a = b := by
  have e := congrArg (fun x => K.add x b) h
  simp only [sub] at e
  rw [K.add_assoc, K.add_comm (K.neg b) b, K.add_neg, K.add_zero, K.zero_add] at e
  exact e

theorem neg_zero : K.neg K.zero = K.zero := by
  have := K.add_neg K.zero
  rw [K.zero_add] at this
  exact this

theorem add_add_add_comm (a b c d : F) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc, ← K.add_assoc b c d, K.add_comm b c, K.add_assoc c b d, ← K.add_assoc]

theorem neg_add (a b : F) : K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  have h : K.add (K.add a b) (K.neg (K.add a b)) = K.add (K.add a b) (K.add (K.neg a) (K.neg b)) := by
    rw [K.add_neg, K.add_add_add_comm, K.add_neg, K.add_neg, K.add_zero]
  exact K.add_left_cancel h

theorem mul_neg (a b : F) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  have h : K.add (K.mul a b) (K.mul a (K.neg b)) = K.add (K.mul a b) (K.neg (K.mul a b)) := by
    rw [← K.mul_add, K.add_neg, K.add_neg, K.mul_zero]
  exact K.add_left_cancel h

theorem neg_neg (a : F) : K.neg (K.neg a) = a := by
  have h : K.add (K.neg a) (K.neg (K.neg a)) = K.add (K.neg a) a := by
    rw [K.add_neg, K.add_comm, K.add_neg]
  exact K.add_left_cancel h

theorem neg_one_mul (a : F) : K.mul (K.neg K.one) a = K.neg a := by
  rw [K.mul_comm, K.mul_neg, K.mul_one]

theorem add_neg_sub (a b : F) : K.add a (K.neg (K.add a (K.neg b))) = b := by
  rw [K.neg_add, K.neg_neg, ← K.add_assoc, K.add_neg, K.zero_add]

theorem sub_add_sub (a b c : F) :
    K.add (K.add a (K.neg b)) (K.add b (K.neg c)) = K.add a (K.neg c) := by
  rw [K.add_assoc, ← K.add_assoc (K.neg b) b, K.add_comm (K.neg b) b, K.add_neg, K.zero_add]

theorem add_sub_add (a b c d : F) :
    K.add (K.add a (K.neg c)) (K.add b (K.neg d)) = K.add (K.add a b) (K.neg (K.add c d)) := by
  rw [K.neg_add, K.add_add_add_comm]

theorem neg_sub_add (x o : F) : K.add (K.neg (K.add x (K.neg o))) (K.neg o) = K.neg x := by
  rw [K.neg_add, K.neg_neg, K.add_assoc, K.add_neg, K.add_zero]

theorem add_neg_add (a y : F) : K.add a (K.neg (K.add a y)) = K.neg y := by
  rw [K.neg_add, ← K.add_assoc, K.add_neg, K.zero_add]

end Fld

end Shield.LemmaU
