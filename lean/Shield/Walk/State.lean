-- NONOS Operating System (AGPL-3.0-or-later)


/-! The first declarations of `Shield.Walk`, which imports this file: `State` to `step_moves_one`. -/

namespace Shield.Walk

structure State where
  nb : Nat
  nf : Nat
  deriving DecidableEq

/-- One piece: a base query if any are left, else a FRI query, else nothing. -/
def step (n : Nat) (s : State) : State :=
  if s.nb < n then ⟨s.nb + 1, s.nf⟩ else if s.nf < n then ⟨s.nb, s.nf + 1⟩ else s

/-- `k` pieces. -/
def run (n : Nat) : Nat → State → State
  | 0, s => s
  | k + 1, s => step n (run n k s)

def accepted (n : Nat) (s : State) : Prop := s.nb = n ∧ s.nf = n

instance (n : Nat) (s : State) : Decidable (accepted n s) :=
  inferInstanceAs (Decidable (s.nb = n ∧ s.nf = n))

theorem run_zero (n : Nat) (s : State) : run n 0 s = s := rfl

theorem run_succ (n k : Nat) (s : State) : run n (k + 1) s = step n (run n k s) := rfl

/-! the three branches of a step -/

theorem step_base (n : Nat) (s : State) (h : s.nb < n) : step n s = ⟨s.nb + 1, s.nf⟩ := by
  unfold step
  rw [if_pos h]

theorem step_fri (n : Nat) (s : State) (h1 : ¬ s.nb < n) (h2 : s.nf < n) :
    step n s = ⟨s.nb, s.nf + 1⟩ := by
  unfold step
  rw [if_neg h1, if_pos h2]

theorem step_done (n : Nat) (s : State) (h1 : ¬ s.nb < n) (h2 : ¬ s.nf < n) : step n s = s := by
  unfold step
  rw [if_neg h1, if_neg h2]

/-! the walks the shipped parameters take -/

theorem walk_of_twelve : accepted 12 (run 12 24 ⟨0, 0⟩) := by decide

set_option maxRecDepth 100000 in
theorem walk_of_thirty_two : accepted 32 (run 32 64 ⟨0, 0⟩) := by decide

theorem walk_of_one : accepted 1 (run 1 2 ⟨0, 0⟩) := by decide

/-- An empty proof is accepted after no pieces at all. -/
theorem walk_of_zero : accepted 0 (run 0 0 ⟨0, 0⟩) := by decide

theorem walk_of_twelve_ends_at : run 12 24 ⟨0, 0⟩ = ⟨12, 12⟩ := by decide

/-- Halfway through, every base query is in and no FRI query has started. -/
theorem walk_of_twelve_halfway : run 12 12 ⟨0, 0⟩ = ⟨12, 0⟩ := by decide

theorem walk_of_twelve_first_fri : run 12 13 ⟨0, 0⟩ = ⟨12, 1⟩ := by decide

theorem walk_of_twelve_short : ∀ k < 24, ¬ accepted 12 (run 12 k ⟨0, 0⟩) := by decide

/-! a step stays inside the bounds -/

theorem step_nb_le (n : Nat) (s : State) (hb : s.nb ≤ n) : (step n s).nb ≤ n := by
  by_cases h1 : s.nb < n
  · have e : (step n s).nb = s.nb + 1 := by simp only [step_base n s h1]
    omega
  · by_cases h2 : s.nf < n
    · have e : (step n s).nb = s.nb := by simp only [step_fri n s h1 h2]
      omega
    · have e : (step n s).nb = s.nb := by simp only [step_done n s h1 h2]
      omega

theorem step_nf_le (n : Nat) (s : State) (hf : s.nf ≤ n) : (step n s).nf ≤ n := by
  by_cases h1 : s.nb < n
  · have e : (step n s).nf = s.nf := by simp only [step_base n s h1]
    omega
  · by_cases h2 : s.nf < n
    · have e : (step n s).nf = s.nf + 1 := by simp only [step_fri n s h1 h2]
      omega
    · have e : (step n s).nf = s.nf := by simp only [step_done n s h1 h2]
      omega

theorem run_le (n : Nat) (s : State) (hb : s.nb ≤ n) (hf : s.nf ≤ n) :
    ∀ k, (run n k s).nb ≤ n ∧ (run n k s).nf ≤ n := by
  intro k
  induction k with
  | zero => exact ⟨hb, hf⟩
  | succ k ih =>
    rw [run_succ]
    exact ⟨step_nb_le n _ ih.1, step_nf_le n _ ih.2⟩

/-- While base queries remain, a step leaves the FRI count alone. -/
theorem base_before_fri (n : Nat) (s : State) (h : s.nb < n) : (step n s).nf = s.nf := by
  simp only [step_base n s h]

/-- A FRI step does not touch the base count. -/
theorem fri_keeps_base (n : Nat) (s : State) (h1 : ¬ s.nb < n) (h2 : s.nf < n) :
    (step n s).nb = s.nb := by
  simp only [step_fri n s h1 h2]

/-- Once accepted, a further piece changes nothing. -/
theorem accepted_is_fixed (n : Nat) (s : State) (h : accepted n s) : step n s = s := by
  obtain ⟨h1, h2⟩ := h
  exact step_done n s (by omega) (by omega)

/-- A step that is not at the end moves exactly one piece forward. -/
theorem step_moves_one (n : Nat) (s : State) (hb : s.nb ≤ n) (hf : s.nf ≤ n)
    (hna : ¬ accepted n s) : (step n s).nb + (step n s).nf = s.nb + s.nf + 1 := by
  by_cases h1 : s.nb < n
  · have e1 : (step n s).nb = s.nb + 1 := by simp only [step_base n s h1]
    have e2 : (step n s).nf = s.nf := by simp only [step_base n s h1]
    omega
  · by_cases h2 : s.nf < n
    · have e1 : (step n s).nb = s.nb := by simp only [step_fri n s h1 h2]
      have e2 : (step n s).nf = s.nf + 1 := by simp only [step_fri n s h1 h2]
      omega
    · exact (hna ⟨by omega, by omega⟩).elim

/-! the walk from the start, for every n -/

end Shield.Walk
