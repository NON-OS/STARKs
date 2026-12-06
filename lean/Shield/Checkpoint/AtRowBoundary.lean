-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.Field

/-! The first declarations of `Shield.Checkpoint`, which imports this file: `atRowBoundary` to `fixed_slot_not_checkpoint`. -/

namespace Shield.Checkpoint

/-! ## The schedule -/

/-- The last round of a compression. -/
def atRowBoundary (l within : Nat) : Bool := within % l == l - 1

/-- The opening boundary: the last row of an opening that has a successor. -/
def opSel (span count opening within : Nat) : Bool :=
  within == span - 1 && opening + 1 < count

/-- The slot injection: every compression's last round but the last one's. -/
def slotFixed (l depth within : Nat) : Bool :=
  atRowBoundary l within && decide (within + l < depth * l)

/-- The checkpoint: the last round of the last compression. -/
def cpSel (l depth within : Nat) : Bool :=
  atRowBoundary l within && within + 1 == depth * l

/-- What the periodic columns hold: each selector is off on an opening boundary. -/
def slotCol (l depth span count opening within : Nat) : Bool :=
  slotFixed l depth within && !opSel span count opening within

def cpCol (l depth span count opening within : Nat) : Bool :=
  cpSel l depth within && !opSel span count opening within

theorem last_mod (l d : Nat) (hl : 1 ≤ l) : ((d + 1) * l - 1) % l = l - 1 := by
  have h : (d + 1) * l - 1 = (l - 1) + l * d := by
    rw [Nat.succ_mul, Nat.mul_comm l d]; omega
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem checkpoint_iff (l depth within : Nat) (hl : 1 ≤ l) (hd : 1 ≤ depth) :
    cpSel l depth within = true ↔ within = depth * l - 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 1 := ⟨depth - 1, by omega⟩
  have hpos : 1 ≤ (d + 1) * l := Nat.mul_le_mul hd hl
  unfold cpSel atRowBoundary
  constructor
  · intro h
    simp at h
    omega
  · intro h
    subst h
    simp [last_mod l d hl]
    omega

theorem checkpoint_not_opening_boundary (l depth span count opening within : Nat)
    (hl : 1 ≤ l) (hspan : span = (depth + 1) * l) (h : cpSel l depth within = true) :
    opSel span count opening within = false := by
  unfold cpSel at h
  simp at h
  unfold opSel
  have : span = depth * l + l := by rw [hspan, Nat.succ_mul]
  simp
  intro h2
  omega

/-- So the checkpoint column holds exactly the checkpoint selector. -/
theorem cpCol_eq (l depth span count opening within : Nat)
    (hl : 1 ≤ l) (hspan : span = (depth + 1) * l) :
    cpCol l depth span count opening within = cpSel l depth within := by
  unfold cpCol
  cases hc : cpSel l depth within
  · simp
  · simp [checkpoint_not_opening_boundary l depth span count opening within hl hspan hc]

theorem fixed_slot_not_checkpoint (l depth within : Nat) (hl : 1 ≤ l)
    (h : cpSel l depth within = true) : slotFixed l depth within = false := by
  unfold cpSel at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hno : decide (within + l < depth * l) = false := decide_eq_false (by omega)
  unfold slotFixed
  rw [hno, Bool.and_false]

end Shield.Checkpoint
