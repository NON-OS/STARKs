-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.Budget

/-! The first sections of `Shield.Allocation`, which imports this file: layouts; concrete objects; per query. -/

namespace Shield.Allocation

open Shield.Budget (memory memory_monotone memory_superadditive)

/-! ## Layouts -/

/-- `bytes32[k]`: a length word and the elements -/
def arrayWords (k : Nat) : Nat := 1 + k

/-- an array of two-word structs: length, one pointer each, then each struct -/
def structArrayWords (n : Nat) : Nat := 1 + n + 2 * n

/-- `bytes memory` of `L` bytes: a length word and the bytes rounded up to words -/
def bytesWords (L : Nat) : Nat := 1 + (L + 31) / 32

theorem structArrayWords_eq (n : Nat) : structArrayWords n = 1 + 3 * n := by
  simp only [structArrayWords]
  omega

theorem arrayWords_data (k : Nat) : arrayWords k - 1 = k := by
  simp only [arrayWords]
  omega

theorem structArrayWords_overhead (n : Nat) : structArrayWords n = 2 * n + (n + 1) := by
  simp only [structArrayWords]
  omega

theorem arrayWords_monotone (a b : Nat) (h : a ≤ b) : arrayWords a ≤ arrayWords b := by
  simp only [arrayWords]
  omega

theorem structArrayWords_monotone (a b : Nat) (h : a ≤ b) :
    structArrayWords a ≤ structArrayWords b := by
  simp only [structArrayWords]
  omega

theorem bytesWords_monotone (a b : Nat) (h : a ≤ b) : bytesWords a ≤ bytesWords b := by
  simp only [bytesWords]
  omega

theorem bytesWords_of_words (n : Nat) : bytesWords (32 * n) = 1 + n := by
  simp only [bytesWords]
  omega

theorem bytesWords_le (L : Nat) : bytesWords L ≤ 2 + L / 32 := by
  simp only [bytesWords]
  omega

theorem bytesWords_covers (L : Nat) : L ≤ 32 * (bytesWords L - 1) := by
  simp only [bytesWords]
  omega

theorem bytesWords_small : bytesWords 0 = 1 ∧ bytesWords 32 = 2 ∧ bytesWords 33 = 3 := by
  decide

/-! ## Concrete objects -/

/-- the 119 Fp2 claims: 238 words of data held in 358 -/
theorem claim_set_words : structArrayWords 119 = 358 := by decide

theorem claim_set_data : 2 * 119 = 238 := by decide

theorem claim_set_overhead : structArrayWords 119 - 2 * 119 = 120 := by decide

theorem claim_set_is_one_plus_three_per_claim : structArrayWords 119 = 1 + 3 * 119 := by
  decide

/-- the proof copied into memory -/
theorem proof_copy_words : bytesWords 621568 = 19425 := by decide

theorem proof_copy_is_whole_words : 621568 = 32 * 19424 := by decide

theorem artifact_copy_words : bytesWords 112436 = 3515 := by decide

theorem calldata_copy_words : bytesWords 113828 = 3559 := by decide

theorem ceiling_copy_words : bytesWords 131072 = 4097 := by decide

/-- a 29-deep authentication path -/
theorem path_words : arrayWords 29 = 30 := by decide

/-- the trace row -/
theorem trace_row_words : arrayWords 41 = 42 := by decide

/-- a quad of four Fp2 structs -/
theorem quad_words : structArrayWords 4 = 13 := by decide

/-! ## Per query -/

/-- deep, trace, comp, periodic and perm paths, and the trace row -/
def oldBaseQueryWords : Nat := 5 * arrayWords 29 + arrayWords 41

theorem old_base_query_words : oldBaseQueryWords = 192 := by decide

def friPathWords : Nat :=
  arrayWords 27 + arrayWords 25 + arrayWords 23 + arrayWords 21 + arrayWords 19 + arrayWords 17

/-- six radix-four layers, depths 27 down to 17 -/
theorem fri_path_words : friPathWords = 138 := by decide

theorem fri_path_words_expanded :
    arrayWords 27 + arrayWords 25 + arrayWords 23 + arrayWords 21 + arrayWords 19 +
      arrayWords 17 = 138 := by
  decide

def friQuadWords : Nat := 6 * structArrayWords 4

theorem fri_quad_words : friQuadWords = 78 := by decide

def oldFriQueryWords : Nat := friPathWords + friQuadWords

theorem old_fri_query_words : oldFriQueryWords = 216 := by decide

theorem old_query_words : oldBaseQueryWords + oldFriQueryWords = 408 := by decide

theorem twelve_queries_of_each :
    12 * oldBaseQueryWords = 2304 ∧ 12 * oldFriQueryWords = 2592 := by
  decide

end Shield.Allocation
