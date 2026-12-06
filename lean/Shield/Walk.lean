-- NONOS Operating System (AGPL-3.0-or-later)
import Shield.Walk.State

/-!
The walk the one-call verifier takes over a proof of `2n` pieces, read off
RealSplitVerifier._walk. Base queries go first while `nb < n`, then FRI
queries while `nf < n`. The chunked path runs the same step and persists
`(nb, nf)` between calls, so it has to land where one call would.
-/

namespace Shield.Walk

/-- The first `n` pieces are all base queries. -/
theorem walk_base (n : Nat) : ∀ k, k ≤ n → run n k ⟨0, 0⟩ = ⟨k, 0⟩ := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    have hk : k < n := by omega
    rw [run_succ, ih (by omega)]
    exact step_base n ⟨k, 0⟩ hk

/-- The next `n` are all FRI queries. -/
theorem walk_fri (n : Nat) : ∀ j, j ≤ n → run n (n + j) ⟨0, 0⟩ = ⟨n, j⟩ := by
  intro j
  induction j with
  | zero =>
    intro _
    show run n n ⟨0, 0⟩ = ⟨n, 0⟩
    exact walk_base n n (Nat.le_refl n)
  | succ j ih =>
    intro h
    have hj : j < n := by omega
    rw [← Nat.add_assoc n j 1, run_succ, ih (by omega)]
    exact step_fri n ⟨n, j⟩ (Nat.lt_irrefl n) hj

/-- Every walk of `2n` pieces from the start is accepted. -/
theorem walk_accepts (n : Nat) : accepted n (run n (2 * n) ⟨0, 0⟩) := by
  have e : 2 * n = n + n := by omega
  rw [e, walk_fri n n (Nat.le_refl n)]
  exact ⟨rfl, rfl⟩

/-- No walk of fewer than `2n` pieces is. -/
theorem walk_short_refused (n k : Nat) (hk : k < 2 * n) : ¬ accepted n (run n k ⟨0, 0⟩) := by
  by_cases hkn : k ≤ n
  · rw [walk_base n k hkn]
    intro h
    obtain ⟨_, h2⟩ := h
    have h3 : (0 : Nat) = n := h2
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
    rw [walk_fri n j (by omega)]
    intro h
    obtain ⟨_, h2⟩ := h
    have h3 : j = n := h2
    omega

/-- A FRI query is only ever seen after the last base query. -/
theorem fri_only_after_base (n k : Nat) (hk : k ≤ 2 * n) (hf : 0 < (run n k ⟨0, 0⟩).nf) :
    (run n k ⟨0, 0⟩).nb = n := by
  by_cases hkn : k ≤ n
  · rw [walk_base n k hkn] at hf
    have h0 : (0 : Nat) < 0 := hf
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
    exact congrArg State.nb (walk_fri n j (by omega))

/-- Extra pieces past the end are absorbed. -/
theorem walk_past_the_end (n : Nat) :
    ∀ j, run n j (run n (2 * n) ⟨0, 0⟩) = run n (2 * n) ⟨0, 0⟩ := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run_succ n j, ih]
    exact accepted_is_fixed n _ (walk_accepts n)

/-! chunks -/

/-- Running `b` pieces then `a` pieces is running `a + b`. -/
theorem run_add (n : Nat) (b : Nat) (s : State) :
    ∀ a, run n (a + b) s = run n a (run n b s) := by
  intro a
  induction a with
  | zero =>
    show run n (0 + b) s = run n b s
    rw [Nat.zero_add]
  | succ a ih =>
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e, run_succ n (a + b) s, run_succ n a (run n b s), ih]

/-- So two calls of any sizes that add up to `2n` accept. -/
theorem chunks_agree (n a b : Nat) (h : a + b = 2 * n) :
    accepted n (run n a (run n b ⟨0, 0⟩)) := by
  rw [← run_add n b ⟨0, 0⟩ a, h]
  exact walk_accepts n

theorem last_chunk_of_one : run 12 24 ⟨0, 0⟩ = run 12 1 (run 12 23 ⟨0, 0⟩) := by decide

theorem chunks_of_eight :
    run 12 8 (run 12 8 (run 12 8 ⟨0, 0⟩)) = ⟨12, 12⟩ := by decide

theorem chunks_uneven :
    run 12 12 (run 12 7 (run 12 5 ⟨0, 0⟩)) = run 12 24 ⟨0, 0⟩ := by decide

/-- A chunk boundary inside the base queries leaves the FRI count at zero. -/
theorem chunk_inside_base : run 12 5 ⟨0, 0⟩ = ⟨5, 0⟩ := by decide

/-- A chunk that straddles the boundary carries on into the FRI queries. -/
theorem chunk_straddles : run 12 10 (run 12 5 ⟨0, 0⟩) = ⟨12, 3⟩ := by decide

/-! the kinds of piece, in order -/

/-- `true` for a base query, `false` for a FRI query, in the order the walk takes them. -/
def pieces (n : Nat) : Nat → State → List Bool
  | 0, _ => []
  | k + 1, s => decide (s.nb < n) :: pieces n k (step n s)

theorem pieces_length (n : Nat) : ∀ k s, (pieces n k s).length = k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro s
    show (pieces n k (step n s)).length + 1 = k + 1
    rw [ih]

/-- Queries of each kind in the shipped proof. -/
def shipped : Nat := 12

theorem shipped_pieces : 2 * shipped = 24 := by decide

theorem shipped_order :
    pieces shipped 24 ⟨0, 0⟩ = List.replicate 12 true ++ List.replicate 12 false := by decide

theorem shipped_base_count : (pieces shipped 24 ⟨0, 0⟩).take 12 = List.replicate 12 true := by
  decide

theorem shipped_fri_count : (pieces shipped 24 ⟨0, 0⟩).drop 12 = List.replicate 12 false := by
  decide

theorem shipped_walk : run shipped (2 * shipped) ⟨0, 0⟩ = ⟨12, 12⟩ := by decide

end Shield.Walk
