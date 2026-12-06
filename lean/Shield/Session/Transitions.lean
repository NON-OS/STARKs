-- NONOS Operating System (AGPL-3.0-or-later)


/-! The first declarations of `Shield.Session`, which imports this file: `Session` to `chunk_ready`. -/

namespace Shield.Session

inductive Phase
  | absent
  | opened
  | ready
  | accepted
  deriving DecidableEq

structure Session where
  phase : Phase
  nb : Nat
  nf : Nat
  deriving DecidableEq

def empty : Session := ⟨Phase.absent, 0, 0⟩

/-- `begin`: only a session that does not exist yet can be opened. -/
def open_ (s : Session) : Option Session :=
  if s.phase = Phase.absent then some ⟨Phase.opened, 0, 0⟩ else none

/-- `computeScalar`: only from an opened session, and only once. -/
def scalar (s : Session) : Option Session :=
  if s.phase = Phase.opened then some ⟨Phase.ready, s.nb, s.nf⟩ else none

/-- One piece, base queries first. -/
def bump (n : Nat) (s : Session) : Session :=
  if s.nb < n then ⟨s.phase, s.nb + 1, s.nf⟩ else ⟨s.phase, s.nb, s.nf + 1⟩

def advance (n : Nat) : Nat → Session → Session
  | 0, s => s
  | c + 1, s => bump n (advance n c s)

/-- The session is accepted once both counts reach `n`. -/
def finish (n : Nat) (t : Session) : Session :=
  if t.nb = n ∧ t.nf = n then ⟨Phase.accepted, t.nb, t.nf⟩ else t

/-- A chunk of `count` pieces: only when ready, and never past the last piece. -/
def chunk (n count : Nat) (s : Session) : Option Session :=
  if s.phase = Phase.ready then
    if s.nb + s.nf + count ≤ 2 * n then some (finish n (advance n count s)) else none
  else none

def isAccepted (s : Session) : Bool := decide (s.phase = Phase.accepted)

/-- `k` chunks of `c` pieces each. -/
def chunks (n c : Nat) : Nat → Option Session → Option Session
  | 0, o => o
  | k + 1, o => (chunks n c k o).bind (chunk n c)

/-- A session opened and given its scalar. -/
def started : Option Session := (open_ empty).bind scalar

/-! the shipped walk, twelve queries of each kind -/

theorem started_is_ready : started = some ⟨Phase.ready, 0, 0⟩ := by decide

theorem one_piece_at_a_time : chunks 12 1 24 started = some ⟨Phase.accepted, 12, 12⟩ := by
  decide

theorem one_piece_short : chunks 12 1 23 started = some ⟨Phase.ready, 12, 11⟩ := by decide

theorem one_piece_short_not_accepted : (chunks 12 1 23 started).map isAccepted = some false := by
  decide

theorem accepted_after_all : (chunks 12 1 24 started).map isAccepted = some true := by decide

/-- ScalarNotReady: a chunk straight after `begin` reverts. -/
theorem chunk_before_scalar : (open_ empty).bind (chunk 12 1) = none := by decide

/-- ScalarAlreadyComputed. -/
theorem scalar_twice : started.bind scalar = none := by decide

/-- AlreadyAccepted. -/
theorem chunk_after_accepted : (chunks 12 1 24 started).bind (chunk 12 1) = none := by decide

theorem open_twice : (open_ empty).bind open_ = none := by decide

theorem open_after_scalar : started.bind open_ = none := by decide

theorem scalar_without_open : scalar empty = none := by decide

theorem chunk_without_open : chunk 12 1 empty = none := by decide

/-- One chunk of every piece accepts in one call. -/
theorem all_at_once : started.bind (chunk 12 24) = some ⟨Phase.accepted, 12, 12⟩ := by decide

/-- One piece too many is refused, not clamped. -/
theorem one_too_many : started.bind (chunk 12 25) = none := by decide

theorem two_halves :
    started.bind (chunk 12 12) = some ⟨Phase.ready, 12, 0⟩ ∧
    (started.bind (chunk 12 12)).bind (chunk 12 12) = some ⟨Phase.accepted, 12, 12⟩ := by
  decide

theorem a_chunk_straddles : started.bind (chunk 12 15) = some ⟨Phase.ready, 12, 3⟩ := by decide

theorem chunks_of_five :
    chunks 12 5 4 started = some ⟨Phase.ready, 12, 8⟩ ∧
    (chunks 12 5 4 started).bind (chunk 12 4) = some ⟨Phase.accepted, 12, 12⟩ := by
  decide

/-- The fifth chunk of five would pass the end, so it reverts. -/
theorem fifth_chunk_of_five : chunks 12 5 5 started = none := by decide

/-! the transitions in general -/

theorem open_only_from_absent (s : Session) (h : s.phase ≠ Phase.absent) : open_ s = none := by
  unfold open_
  rw [if_neg h]

theorem scalar_only_from_opened (s : Session) (h : s.phase ≠ Phase.opened) : scalar s = none := by
  unfold scalar
  rw [if_neg h]

theorem scalar_readies (s t : Session) (h : scalar s = some t) :
    t.phase = Phase.ready ∧ t.nb = s.nb ∧ t.nf = s.nf := by
  unfold scalar at h
  by_cases hp : s.phase = Phase.opened
  · rw [if_pos hp] at h
    have e := Option.some.inj h
    subst e
    exact ⟨rfl, rfl, rfl⟩
  · rw [if_neg hp] at h
    cases h

/-- The scalar runs at most once. -/
theorem scalar_once (s t : Session) (h : scalar s = some t) : scalar t = none := by
  obtain ⟨hp, _, _⟩ := scalar_readies s t h
  exact scalar_only_from_opened t (by rw [hp]; decide)

theorem chunk_only_when_ready (n c : Nat) (s : Session) (h : s.phase ≠ Phase.ready) :
    chunk n c s = none := by
  unfold chunk
  rw [if_neg h]

theorem accepted_refuses (n c : Nat) (s : Session) (h : s.phase = Phase.accepted) :
    chunk n c s = none :=
  chunk_only_when_ready n c s (by rw [h]; decide)

theorem too_many_refused (n c : Nat) (s : Session) (h : s.nb + s.nf + c > 2 * n) :
    chunk n c s = none := by
  unfold chunk
  have hc : ¬ (s.nb + s.nf + c ≤ 2 * n) := by omega
  rw [if_neg hc]
  by_cases hp : s.phase = Phase.ready
  · rw [if_pos hp]
  · rw [if_neg hp]

/-- A count of one more than the pieces left always reverts. -/
theorem one_past_the_end (n : Nat) (s : Session) :
    chunk n (2 * n - (s.nb + s.nf) + 1) s = none :=
  too_many_refused n (2 * n - (s.nb + s.nf) + 1) s (by omega)

theorem chunk_ready (n c : Nat) (s : Session) (hp : s.phase = Phase.ready)
    (hc : s.nb + s.nf + c ≤ 2 * n) : chunk n c s = some (finish n (advance n c s)) := by
  unfold chunk
  rw [if_pos hp, if_pos hc]

end Shield.Session
