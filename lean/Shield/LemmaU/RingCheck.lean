-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Fld

/-!
# Ring identities over a field, by reflection

Core Lean has no `ring`. An identity between two expressions over an `Fld`
is checked here by expanding both into signed monomials (`expand`), sorting
the variables of each monomial, and cancelling each monomial against its
negation (`cancel`). `check_sound`: when the check says true, the two
expressions are equal in every field and under every assignment. Repeated
monomials stand for integer coefficients, so no integer cast is needed.
-/

namespace Shield.LemmaU

/-- An expression over variables numbered by Nat. -/
inductive Ex where
  | v : Nat → Ex
  | z : Ex
  | o : Ex
  | add : Ex → Ex → Ex
  | mul : Ex → Ex → Ex
  | neg : Ex → Ex

/-- A signed monomial: true for a minus sign, and its variables. -/
abbrev Mon := Bool × List Nat

def flip (m : Mon) : Mon := (!m.1, m.2)

def mulMon (x y : Mon) : Mon := (x.1 != y.1, x.2 ++ y.2)

def expand : Ex → List Mon
  | .v i => [(false, [i])]
  | .z => []
  | .o => [(false, [])]
  | .add a b => expand a ++ expand b
  | .mul a b => (expand a).flatMap fun x => (expand b).map (mulMon x)
  | .neg a => (expand a).map flip

def insertN (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => if x ≤ y then x :: y :: l else y :: insertN x l

def sortN : List Nat → List Nat
  | [] => []
  | x :: l => insertN x (sortN l)

/-- Cancel each monomial against its negation; true when nothing is left. -/
def cancel : List Mon → Nat → Bool
  | [], _ => true
  | _ :: _, 0 => false
  | x :: l, fuel + 1 => if flip x ∈ l then cancel (l.erase (flip x)) fuel else false

def check (e1 e2 : Ex) : Bool :=
  let l := (expand (.add e1 (.neg e2))).map fun m => (m.1, sortN m.2)
  cancel l l.length

variable {F : Type} (K : Fld F) (env : Nat → F)

def den : Ex → F
  | .v i => env i
  | .z => K.zero
  | .o => K.one
  | .add a b => K.add (den a) (den b)
  | .mul a b => K.mul (den a) (den b)
  | .neg a => K.neg (den a)

def prodN (l : List Nat) : F := l.foldr (fun i r => K.mul (env i) r) K.one

def monDen (m : Mon) : F := if m.1 then K.neg (prodN K env m.2) else prodN K env m.2

def sumDen (l : List Mon) : F := l.foldr (fun m r => K.add (monDen K env m) r) K.zero

theorem prodN_cons (i : Nat) (l : List Nat) : prodN K env (i :: l) = K.mul (env i) (prodN K env l) := rfl

theorem sumDen_cons (m : Mon) (l : List Mon) : sumDen K env (m :: l) = K.add (monDen K env m) (sumDen K env l) :=
  rfl

theorem add_left_comm (a b c : F) : K.add a (K.add b c) = K.add b (K.add a c) := by
  rw [← K.add_assoc, K.add_comm a b, K.add_assoc]

theorem mul_left_comm (a b c : F) : K.mul a (K.mul b c) = K.mul b (K.mul a c) := by
  rw [← K.mul_assoc, K.mul_comm a b, K.mul_assoc]

theorem neg_mul (a b : F) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, Fld.mul_neg, K.mul_comm]

theorem sumDen_append (a b : List Mon) : sumDen K env (a ++ b) = K.add (sumDen K env a) (sumDen K env b) := by
  induction a with
  | nil => simp [sumDen, Fld.zero_add]
  | cons x a ih => simp only [sumDen, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih, K.add_assoc]

theorem monDen_flip (m : Mon) : monDen K env (flip m) = K.neg (monDen K env m) := by
  cases m with
  | mk s l => cases s <;> simp [monDen, flip, Fld.neg_neg]

theorem sumDen_flip (a : List Mon) : sumDen K env (a.map flip) = K.neg (sumDen K env a) := by
  induction a with
  | nil => simp [sumDen, Fld.neg_zero]
  | cons x a ih =>
    simp only [sumDen, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, monDen_flip, Fld.neg_add]

theorem prodN_append (a b : List Nat) : prodN K env (a ++ b) = K.mul (prodN K env a) (prodN K env b) := by
  induction a with
  | nil => simp [prodN, Fld.one_mul]
  | cons x a ih => simp only [prodN, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih, K.mul_assoc]

theorem monDen_mul (x y : Mon) : monDen K env (mulMon x y) = K.mul (monDen K env x) (monDen K env y) := by
  cases x with
  | mk s l => cases y with
    | mk t m => cases s <;> cases t <;>
      simp [monDen, mulMon, prodN_append, Fld.mul_neg, neg_mul, Fld.neg_neg]

theorem sumDen_map_mul (x : Mon) (b : List Mon) :
    sumDen K env (b.map (mulMon x)) = K.mul (monDen K env x) (sumDen K env b) := by
  induction b with
  | nil => simp [sumDen, Fld.mul_zero]
  | cons y b ih =>
    simp only [sumDen, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, monDen_mul, K.mul_add]

theorem sumDen_flatMap (a b : List Mon) :
    sumDen K env (a.flatMap fun x => b.map (mulMon x)) = K.mul (sumDen K env a) (sumDen K env b) := by
  induction a with
  | nil => simp [sumDen, Fld.zero_mul]
  | cons x a ih =>
    rw [List.flatMap_cons, sumDen_append, ih, sumDen_map_mul]
    simp only [sumDen, List.foldr_cons]
    rw [Fld.add_mul]

theorem expand_sound : ∀ e : Ex, sumDen K env (expand e) = den K env e
  | .v i => by simp [expand, sumDen, monDen, prodN, den, K.mul_one, K.add_zero]
  | .z => rfl
  | .o => by simp [expand, sumDen, monDen, prodN, den, K.add_zero]
  | .add a b => by rw [expand, sumDen_append, expand_sound a, expand_sound b]; rfl
  | .mul a b => by rw [expand, sumDen_flatMap, expand_sound a, expand_sound b]; rfl
  | .neg a => by rw [expand, sumDen_flip, expand_sound a]; rfl

theorem prodN_insert (x : Nat) : ∀ l, prodN K env (insertN x l) = K.mul (env x) (prodN K env l)
  | [] => rfl
  | y :: l => by
    unfold insertN
    split
    · rfl
    · rw [prodN_cons, prodN_insert x l, prodN_cons, mul_left_comm]

theorem prodN_sort : ∀ l, prodN K env (sortN l) = prodN K env l
  | [] => rfl
  | x :: l => by rw [sortN, prodN_insert, prodN_sort l]; rfl

theorem sumDen_sort (l : List Mon) :
    sumDen K env (l.map fun m => (m.1, sortN m.2)) = sumDen K env l := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    simp only [sumDen, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [monDen, prodN_sort]

theorem sumDen_erase (x : Mon) : ∀ l : List Mon, x ∈ l →
    sumDen K env l = K.add (monDen K env x) (sumDen K env (l.erase x))
  | [], h => absurd h (List.not_mem_nil _)
  | y :: l, h => by
    by_cases hy : y = x
    · subst hy; simp [List.erase_cons_head, sumDen]
    · have hx : x ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hy
        · exact h
      rw [List.erase_cons_tail (by simpa using hy), sumDen_cons, sumDen_cons, sumDen_erase x l hx, add_left_comm]

theorem cancel_sound : ∀ (fuel : Nat) (l : List Mon), cancel l fuel = true → sumDen K env l = K.zero
  | _, [], _ => rfl
  | 0, _ :: _, h => by simp [cancel] at h
  | fuel + 1, x :: l, h => by
    unfold cancel at h
    split at h
    · rename_i hm
      rw [sumDen_cons, sumDen_erase K env (flip x) l hm, cancel_sound fuel _ h, K.add_zero, monDen_flip,
        K.add_neg]
    · simp at h

/-- When the check holds, the two expressions are equal. -/
theorem check_sound (e1 e2 : Ex) (h : check e1 e2 = true) : den K env e1 = den K env e2 := by
  have h0 := cancel_sound K env _ _ h
  rw [sumDen_sort, expand_sound] at h0
  exact Fld.eq_of_sub_eq_zero K h0

/-- The check proves (x + y)(x - y) = x x - y y, and refuses x = y. -/
theorem check_examples :
    check (.mul (.add (.v 0) (.v 1)) (.add (.v 0) (.neg (.v 1))))
      (.add (.mul (.v 0) (.v 0)) (.neg (.mul (.v 1) (.v 1)))) = true ∧
    check (.v 0) (.v 1) = false := by decide

end Shield.LemmaU
