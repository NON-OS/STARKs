-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.Budget
import Shield.Allocation.Layouts

/-!
What the old reader allocated, in 32-byte words, and what the high-water mark
charged for it. Solidity never frees memory, so every allocation in a loop
raises the mark and the square term prices the late iterations highest.
-/

namespace Shield.Allocation

open Shield.Budget (memory memory_monotone memory_superadditive)

/-! ## The Horner loop -/

def hornerSteps : Nat := 512
def queries : Nat := 12

/-- two 2-word structs a step -/
def hornerWordsPerQuery : Nat := hornerSteps * (2 * 2)

theorem horner_words_per_query : hornerWordsPerQuery = 2048 := by decide

theorem horner_words_per_query_as_steps : 4 * 512 = 2048 := by decide

def hornerWords : Nat := queries * hornerWordsPerQuery

theorem horner_words : hornerWords = 24576 := by decide

theorem horner_words_as_queries : 12 * 2048 = 24576 := by decide

theorem horner_words_agree_with_budget : hornerWords = 512 * 12 * 2 * 2 := by decide

/-! ## What the mark charged -/

def measuredMark : Nat := 18563

def oldMark : Nat := measuredMark + hornerWords

theorem old_mark : oldMark = 43139 := by decide

theorem memory_at_measured_mark : memory measuredMark = 728706 := by decide

theorem memory_at_old_mark : memory oldMark = 3764130 := by decide

/-- the Horner words alone cost over three million gas of memory -/
theorem horner_memory_cost : memory (18563 + 24576) - memory 18563 > 3000000 := by decide

theorem horner_memory_cost_exact : memory (18563 + 24576) - memory 18563 = 3035424 := by
  decide

/-- the arithmetic the loop does, at 40 gas a step -/
def hornerArithmetic : Nat := queries * hornerSteps * 40

theorem horner_arithmetic : hornerArithmetic = 245760 := by decide

theorem horner_arithmetic_literal : 12 * 512 * 40 = 245760 := by decide

/-- dropping the words saves more than twelve times the arithmetic they served -/
theorem saving_exceeds_twelve_times_the_arithmetic :
    (3 * 43139 + 43139 * 43139 / 512) -
        (3 * (43139 - 24576) + (43139 - 24576) * (43139 - 24576) / 512) >
      12 * (12 * 512 * 40) := by
  decide

theorem saving_through_memory :
    memory oldMark - memory (oldMark - hornerWords) > 12 * hornerArithmetic := by
  decide

/-- the same words allocated from an empty frame cost far less -/
theorem horner_words_from_empty : memory hornerWords = 1253376 := by decide

theorem position_matters :
    memory hornerWords < memory (measuredMark + hornerWords) - memory measuredMark := by
  decide

/-- one query's base and FRI objects on top of the measured mark -/
theorem base_query_on_the_mark : memory (18563 + 192) - memory 18563 = 14570 := by decide

theorem fri_query_on_the_mark : memory (18563 + 216) - memory 18563 = 16402 := by decide

/-! ## Allocation in a loop -/

/-- the mark after `q` iterations of `a` words each, from `w0` -/
def markAfter (w0 a q : Nat) : Nat := w0 + a * q

theorem markAfter_zero (w0 a : Nat) : markAfter w0 a 0 = w0 := by
  simp only [markAfter, Nat.mul_zero, Nat.add_zero]

theorem markAfter_succ (w0 a q : Nat) : markAfter w0 a (q + 1) = markAfter w0 a q + a := by
  simp only [markAfter, Nat.mul_add, Nat.mul_one]
  omega

theorem mark_rises (w0 a q : Nat) : markAfter w0 a q ≤ markAfter w0 a (q + 1) := by
  simp only [markAfter]
  have h : a * q ≤ a * (q + 1) := Nat.mul_le_mul (Nat.le_refl a) (Nat.le_succ q)
  omega

/-- every iteration costs something or nothing, never a refund -/
theorem memory_after_monotone (w0 a q : Nat) :
    memory (markAfter w0 a q) ≤ memory (markAfter w0 a (q + 1)) :=
  memory_monotone _ _ (mark_rises w0 a q)

theorem mark_rises_le (w0 a q r : Nat) (h : q ≤ r) : markAfter w0 a q ≤ markAfter w0 a r := by
  simp only [markAfter]
  have h' : a * q ≤ a * r := Nat.mul_le_mul (Nat.le_refl a) h
  omega

theorem memory_after_monotone_le (w0 a q r : Nat) (h : q ≤ r) :
    memory (markAfter w0 a q) ≤ memory (markAfter w0 a r) :=
  memory_monotone _ _ (mark_rises_le w0 a q r h)

/-- a loop in one frame costs at least the start plus the loop alone -/
theorem loop_superadditive (w0 a q : Nat) :
    memory w0 + memory (a * q) ≤ memory (markAfter w0 a q) :=
  memory_superadditive w0 (a * q)

theorem horner_is_a_loop : markAfter measuredMark hornerWordsPerQuery queries = oldMark := by
  decide

/-- the step from nothing to one iteration -/
theorem first_step :
    memory (markAfter 20000 4531 1) - memory (markAfter 20000 4531 0) = 407674 := by
  decide

/-- the step from 31 iterations to 32 -/
theorem last_step :
    memory (markAfter 20000 4531 32) - memory (markAfter 20000 4531 31) = 2893725 := by
  decide

/-- the same allocation costs more late in the loop than early -/
theorem late_steps_cost_more :
    memory (markAfter 20000 4531 1) - memory (markAfter 20000 4531 0) <
      memory (markAfter 20000 4531 32) - memory (markAfter 20000 4531 31) := by
  decide

theorem thirty_two_iterations_reach : markAfter 20000 4531 32 = 164992 := by decide

end Shield.Allocation
