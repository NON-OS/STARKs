-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Fld

/-!
# Polynomials as coefficient lists

A polynomial is the list of its coefficients, lowest first; trailing zeros
are allowed, and two lists are the same polynomial when every coefficient
agrees (`Eqv`). Addition, scaling, the shift by X and the product are given
on lists, each with the coefficient it has at n; every later proof goes
through those coefficient lemmas.
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F)

/-- The coefficient of X^n. -/
def c (p : List F) (n : Nat) : F := p.getD n K.zero

/-- Same polynomial: every coefficient agrees. -/
def Eqv (p q : List F) : Prop := ∀ n, c K p n = c K q n

def addP : List F → List F → List F
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => K.add a b :: addP p q

def smulP (a : F) (p : List F) : List F := p.map (K.mul a)

/-- X times p. -/
def shiftP (p : List F) : List F := K.zero :: p

def negP (p : List F) : List F := p.map K.neg

def mulP : List F → List F → List F
  | [], _ => []
  | a :: p, q => addP K (smulP K a q) (shiftP K (mulP p q))

/-- X^k. -/
def xpow : Nat → List F
  | 0 => [K.one]
  | k + 1 => shiftP K (xpow k)

theorem c_nil (n : Nat) : c K [] n = K.zero := by simp [c]

theorem c_cons_zero (a : F) (p : List F) : c K (a :: p) 0 = a := by simp [c]

theorem c_cons_succ (a : F) (p : List F) (n : Nat) : c K (a :: p) (n + 1) = c K p n := by simp [c]

theorem c_ge (p : List F) {n : Nat} (h : p.length ≤ n) : c K p n = K.zero := by
  simp [c, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem c_addP : ∀ (p q : List F) (n : Nat), c K (addP K p q) n = K.add (c K p n) (c K q n)
  | [], q, n => by simp [addP, c_nil, K.zero_add]
  | a :: p, [], n => by simp [addP, c_nil, K.add_zero]
  | a :: p, b :: q, 0 => by simp [addP, c_cons_zero]
  | a :: p, b :: q, n + 1 => by simp [addP, c_cons_succ, c_addP p q n]

theorem c_smulP (a : F) (p : List F) (n : Nat) : c K (smulP K a p) n = K.mul a (c K p n) := by
  induction p generalizing n with
  | nil => simp [smulP, c_nil, K.mul_zero]
  | cons b p ih =>
    cases n with
    | zero => simp [smulP, c_cons_zero]
    | succ n => simpa [smulP, c_cons_succ] using ih n

theorem c_negP (p : List F) (n : Nat) : c K (negP K p) n = K.neg (c K p n) := by
  induction p generalizing n with
  | nil => simp [negP, c_nil, K.neg_zero]
  | cons b p ih =>
    cases n with
    | zero => simp [negP, c_cons_zero]
    | succ n => simpa [negP, c_cons_succ] using ih n

theorem c_shiftP_zero (p : List F) : c K (shiftP K p) 0 = K.zero := c_cons_zero K _ _

theorem c_shiftP_succ (p : List F) (n : Nat) : c K (shiftP K p) (n + 1) = c K p n := c_cons_succ K _ _ _

theorem length_addP : ∀ p q : List F, (addP K p q).length = max p.length q.length
  | [], q => by simp [addP]
  | a :: p, [] => by simp [addP]
  | a :: p, b :: q => by simp [addP, length_addP p q, Nat.succ_max_succ]

theorem length_mulP : ∀ p q : List F, (mulP K p q).length ≤ p.length + q.length
  | [], q => by simp [mulP]
  | a :: p, q => by
    have := length_mulP p q
    simp only [mulP, length_addP, smulP, List.length_map, shiftP, List.length_cons]
    omega

theorem eqv_refl (p : List F) : Eqv K p p := fun _ => rfl

theorem eqv_symm {p q : List F} (h : Eqv K p q) : Eqv K q p := fun n => (h n).symm

theorem eqv_trans {p q r : List F} (h : Eqv K p q) (h' : Eqv K q r) : Eqv K p r := fun n => (h n).trans (h' n)

end Shield.LemmaU
