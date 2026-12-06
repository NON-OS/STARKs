-- NONOS Operating System (AGPL-3.0-or-later)


/-! The first declarations of `Shield.Ladder`, which imports this file: `radixFourWired` to `the_first_step_is_over_the_cap`. -/

namespace Shield.Ladder

/-! the gas test figures, one per fix -/

def radixFourWired : Nat := 23182679
def hornerNoAlloc : Nat := 12069603
def foldOnStack : Nat := 11245248
def hornerYul : Nat := 9752952
def finalAbsorbBatch : Nat := 9163767
def friPathsInPlace : Nat := 8876381

def ladder : List Nat := [23182679, 12069603, 11245248, 9752952, 9163767, 8876381]

theorem ladder_is_the_named_steps :
    ladder = [radixFourWired, hornerNoAlloc, foldOnStack, hornerYul, finalAbsorbBatch,
      friPathsInPlace] := rfl

theorem ladder_length : ladder.length = 6 := by decide

theorem ladder_head : ladder.head? = some radixFourWired := rfl

/-- execution left under the cap after base and calldata, from Budget -/
def executionBudget : Nat := 14987276
def cap : Nat := 16777216

theorem the_budget_is_under_the_cap : cap - executionBudget = 1789940 := by decide

theorem base_and_calldata_are_the_difference : 21000 + 1768940 = cap - executionBudget := by
  decide

/-! strictly falling -/

/-- the head of the list, if any, is below `a` -/
def headBelow (a : Nat) : List Nat → Prop
  | [] => True
  | b :: _ => b < a

/-- each element strictly greater than the next -/
def descending : List Nat → Prop
  | [] => True
  | a :: l => headBelow a l ∧ descending l

def decHeadBelow (a : Nat) : (l : List Nat) → Decidable (headBelow a l)
  | [] => isTrue trivial
  | b :: _ => Nat.decLt b a

instance (a : Nat) (l : List Nat) : Decidable (headBelow a l) := decHeadBelow a l

def decDescending : (l : List Nat) → Decidable (descending l)
  | [] => isTrue trivial
  | a :: l =>
    match decHeadBelow a l, decDescending l with
    | isTrue h₁, isTrue h₂ => isTrue (And.intro h₁ h₂)
    | isFalse h₁, _ => isFalse (fun h => h₁ (And.left h))
    | _, isFalse h₂ => isFalse (fun h => h₂ (And.right h))

instance (l : List Nat) : Decidable (descending l) := decDescending l

theorem descending_ladder : descending ladder := by decide

theorem the_named_steps_descend :
    radixFourWired > hornerNoAlloc ∧ hornerNoAlloc > foldOnStack ∧ foldOnStack > hornerYul ∧
    hornerYul > finalAbsorbBatch ∧ finalAbsorbBatch > friPathsInPlace := by decide

theorem descending_head (a b : Nat) (l : List Nat) (h : descending (a :: b :: l)) : a > b :=
  And.left h

theorem descending_tail (a : Nat) (l : List Nat) (h : descending (a :: l)) : descending l :=
  And.right h

theorem descending_drop_one (l : List Nat) (h : descending l) : descending (l.drop 1) := by
  cases l with
  | nil => exact trivial
  | cons a t => exact And.right h

/-- every later element of a descending list is below its head -/
theorem descending_bounds (a : Nat) (l : List Nat) : descending (a :: l) → ∀ x ∈ l, x < a := by
  induction l generalizing a with
  | nil =>
    intro _ x hx
    cases hx
  | cons b t ih =>
    intro h x hx
    have hab : b < a := And.left h
    have ht : descending (b :: t) := And.right h
    cases List.mem_cons.mp hx with
    | inl e => omega
    | inr hm =>
      have hxb := ih b ht x hm
      omega

theorem the_first_step_is_the_highest : ∀ x ∈ ladder.drop 1, x < radixFourWired :=
  descending_bounds radixFourWired (ladder.drop 1) descending_ladder

theorem the_last_step_is_the_lowest : ∀ x ∈ ladder, friPathsInPlace ≤ x := by decide

/-! against the budget -/

def underBudget (g : Nat) : Prop := g ≤ executionBudget

instance (g : Nat) : Decidable (underBudget g) := Nat.decLe g executionBudget

theorem only_the_first_step_is_over_budget :
    executionBudget < radixFourWired ∧ hornerNoAlloc ≤ executionBudget ∧
    foldOnStack ≤ executionBudget ∧ hornerYul ≤ executionBudget ∧
    finalAbsorbBatch ≤ executionBudget ∧ friPathsInPlace ≤ executionBudget := by decide

theorem every_later_step_is_under_budget : ∀ x ∈ ladder.drop 1, x ≤ executionBudget := by
  decide

theorem every_step_is_the_first_or_under_budget :
    ∀ x ∈ ladder, x = radixFourWired ∨ underBudget x := by decide

theorem the_first_step_is_over_the_cap : cap < radixFourWired := by decide

end Shield.Ladder
