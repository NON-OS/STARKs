-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Fermat
import Shield.LemmaU.Fld

/-!
# Fin q is a field for a prime q

`zmod q hq : Fld (Fin q)`: the residues below q with addition and product
modulo q, the negation q - x, and the inverse x^(q-2), which is an inverse
of a nonzero x by Fermat (`fermat_unit`). Every law is a fact about Nat
modulo q.
-/

namespace Shield.Prime

open Shield.LemmaU (Fld)


theorem mul_mod_mod' (a b c : Nat) : a * (b % c) % c = a * b % c := by
  rw [Nat.mul_comm, Nat.mod_mul_mod, Nat.mul_comm]

theorem q_pos {q : Nat} (hq : IsPrime q) : 0 < q := by have := hq.1; omega

def zadd {q : Nat} (hq : IsPrime q) (a b : Fin q) : Fin q := ⟨(a.val + b.val) % q, Nat.mod_lt _ (q_pos hq)⟩
def zmul {q : Nat} (hq : IsPrime q) (a b : Fin q) : Fin q := ⟨(a.val * b.val) % q, Nat.mod_lt _ (q_pos hq)⟩
def zneg {q : Nat} (hq : IsPrime q) (a : Fin q) : Fin q := ⟨(q - a.val) % q, Nat.mod_lt _ (q_pos hq)⟩
def zinv {q : Nat} (hq : IsPrime q) (a : Fin q) : Fin q := ⟨a.val ^ (q - 2) % q, Nat.mod_lt _ (q_pos hq)⟩
def zzero {q : Nat} (hq : IsPrime q) : Fin q := ⟨0, q_pos hq⟩
def zone {q : Nat} (hq : IsPrime q) : Fin q := ⟨1, by have := hq.1; omega⟩

/-- Fin q, q prime, as a field. -/
def zmod (q : Nat) (hq : IsPrime q) : Fld (Fin q) where
  zero := zzero hq
  one := zone hq
  add := zadd hq
  mul := zmul hq
  neg := zneg hq
  inv := zinv hq
  add_assoc a b c := Fin.ext (by simp only [zadd, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  add_comm a b := Fin.ext (by simp only [zadd, Nat.add_comm])
  add_zero a := Fin.ext (by simp only [zadd, zzero, Nat.add_zero, Nat.mod_eq_of_lt a.isLt])
  add_neg a := Fin.ext (by
    simp only [zadd, zneg, zzero, Nat.add_mod_mod]
    rw [show a.val + (q - a.val) = q by have := a.isLt; omega, Nat.mod_self])
  mul_assoc a b c := Fin.ext (by simp only [zmul, Nat.mod_mul_mod, mul_mod_mod', Nat.mul_assoc])
  mul_comm a b := Fin.ext (by simp only [zmul, Nat.mul_comm])
  mul_one a := Fin.ext (by simp only [zmul, zone, Nat.mul_one, Nat.mod_eq_of_lt a.isLt])
  mul_add a b c := Fin.ext (by
    simp only [zmul, zadd, mul_mod_mod', Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add])
  mul_inv a ha := Fin.ext (by
    simp only [zmul, zinv, zone, mul_mod_mod']
    have h0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
    have hnd : ¬ q ∣ a.val := fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h) (by have := a.isLt; omega)
    have h2 := hq.1
    rw [← Nat.pow_succ', show (q - 2).succ = q - 1 by omega]
    exact fermat_unit hq hnd)
  zero_ne_one h := by
    have := congrArg Fin.val h
    simp [zzero, zone] at this

end Shield.Prime
