-- NONOS Operating System (AGPL-3.0-or-later)


/-! The first sections of `Shield.Poseidon`, which imports this file: blocks; lanes consumed. -/

namespace Shield.Poseidon

def width : Nat := 8
def rate : Nat := 4
def capacity : Nat := 4

theorem rate_plus_capacity_is_width : rate + capacity = width := by decide

theorem rate_is_half_the_width : 2 * rate = width := by decide

/-- the capacity in bits, four 64-bit lanes -/
theorem capacity_bits : capacity * 64 = 256 := by decide

theorem capacity_collision_bits : capacity * 64 / 2 = 128 := by decide

/-! ## Blocks -/

/-- permutations to absorb `n` elements -/
def blocks (n : Nat) : Nat := (n + rate - 1) / rate

theorem blocks_of_the_publics : blocks 32 = 8 := by decide

/-- a 32-byte identity is four 8-byte words, one block -/
theorem blocks_of_an_identity : blocks 4 = 1 := by decide

theorem blocks_of_the_frame : blocks 82 = 21 := by decide

theorem blocks_of_the_claims : blocks 119 = 30 := by decide

theorem blocks_of_nothing : blocks 0 = 0 := by decide

theorem blocks_of_one : blocks 1 = 1 := by decide

theorem an_identity_is_four_words : 32 / 8 = 4 := by decide

theorem blocks_of_whole_blocks (k : Nat) : blocks (4 * k) = k := by
  unfold blocks rate
  omega

theorem blocks_cover_the_input (n : Nat) : n ≤ blocks n * rate := by
  unfold blocks rate
  omega

theorem blocks_are_tight (n : Nat) : blocks n * rate < n + rate := by
  unfold blocks rate
  omega

theorem padding_is_under_one_block (n : Nat) : blocks n * rate - n < rate := by
  unfold blocks rate
  omega

theorem one_more_block (n : Nat) : blocks (n + 4) = blocks n + 1 := by
  unfold blocks rate
  omega

theorem blocks_are_monotone (a b : Nat) (h : a ≤ b) : blocks a ≤ blocks b := by
  unfold blocks rate
  omega

theorem blocks_are_zero_only_for_nothing (n : Nat) : blocks n = 0 ↔ n = 0 := by
  unfold blocks rate
  constructor
  · intro a
    omega
  · intro a
    omega

theorem blocks_split_at_whole_blocks (a k : Nat) : blocks (a + 4 * k) = blocks a + k := by
  unfold blocks rate
  omega

/-- absorbing two inputs separately never costs less than absorbing them together -/
theorem separate_absorbs_cost_at_least_joint (a b : Nat) :
    blocks (a + b) ≤ blocks a + blocks b := by
  unfold blocks rate
  omega

theorem separate_absorbs_cost_at_most_one_more (a b : Nat) :
    blocks a + blocks b ≤ blocks (a + b) + 1 := by
  unfold blocks rate
  omega

/-! ## Lanes consumed -/

/-- lanes a message occupies, padding included -/
def lanes (n : Nat) : Nat := blocks n * rate

theorem lanes_of_the_publics : lanes 32 = 32 := by decide

theorem lanes_of_the_frame : lanes 82 = 84 := by decide

theorem lanes_of_the_claims : lanes 119 = 120 := by decide

theorem the_publics_need_no_padding : lanes 32 - 32 = 0 := by decide

theorem the_frame_pads_two_lanes : lanes 82 - 82 = 2 := by decide

theorem the_claims_pad_one_lane : lanes 119 - 119 = 1 := by decide

end Shield.Poseidon
