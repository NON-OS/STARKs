-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.Layout

/-! The first sections of `Shield.Wire`, which imports this file: slices; little endian words; canonical field words. -/

namespace Shield.Wire

/-! ## Slices -/

/-- Where the reader is. -/
structure Reader where
  off : Nat
  deriving DecidableEq

def Reader.advance (c : Reader) (n : Nat) : Reader := ⟨c.off + n⟩

/-- `n` bytes at `off`, or nothing when they run past the end. -/
def slice (b : List Nat) (off n : Nat) : Option (List Nat) :=
  if off + n ≤ b.length then some ((b.drop off).take n) else none

/-- A read returns the bytes and the cursor after them. -/
def read (b : List Nat) (c : Reader) (n : Nat) : Option (List Nat × Reader) :=
  (slice b c.off n).map (fun s => (s, c.advance n))

theorem slice_refuses_past_the_end (b : List Nat) (off n : Nat) (h : b.length < off + n) :
    slice b off n = none := by
  unfold slice
  rw [if_neg (show ¬ (off + n ≤ b.length) by omega)]

theorem slice_accepts (b : List Nat) (off n : Nat) (h : off + n ≤ b.length) :
    slice b off n = some ((b.drop off).take n) := by
  unfold slice
  rw [if_pos h]

theorem an_accepted_slice_has_the_asked_length (b s : List Nat) (off n : Nat)
    (h : off + n ≤ b.length) (hs : slice b off n = some s) : s.length = n := by
  rw [slice_accepts b off n h] at hs
  have e := Option.some.inj hs
  rw [← e, List.length_take, List.length_drop]
  exact Nat.min_eq_left (by omega)

theorem take_all (b : List Nat) : b.take b.length = b := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
    show x :: xs.take xs.length = x :: xs
    rw [ih]

theorem slicing_everything_from_zero_is_the_list (b : List Nat) :
    slice b 0 b.length = some b := by
  rw [slice_accepts b 0 b.length (by omega)]
  show some (b.take b.length) = some b
  rw [take_all]

theorem an_empty_slice_inside_the_list_is_empty (b : List Nat) (off : Nat)
    (h : off ≤ b.length) : slice b off 0 = some [] := by
  have e := slice_accepts b off 0 (by omega)
  exact e

theorem advance_adds (c : Reader) (m n : Nat) :
    (c.advance m).advance n = c.advance (m + n) :=
  congrArg Reader.mk (by omega : c.off + m + n = c.off + (m + n))

theorem read_refuses_past_the_end (b : List Nat) (c : Reader) (n : Nat)
    (h : b.length < c.off + n) : read b c n = none := by
  simp only [read, slice_refuses_past_the_end b c.off n h, Option.map]

theorem read_accepts (b : List Nat) (c : Reader) (n : Nat) (h : c.off + n ≤ b.length) :
    read b c n = some ((b.drop c.off).take n, c.advance n) := by
  simp only [read, slice_accepts b c.off n h, Option.map]

theorem slice_examples :
    slice [1, 2, 3, 4] 1 2 = some [2, 3] ∧
    slice [1, 2, 3, 4] 3 2 = none ∧
    slice [1, 2, 3, 4] 0 4 = some [1, 2, 3, 4] ∧
    slice [1, 2, 3, 4] 4 0 = some [] ∧
    slice [] 0 1 = none := by decide

theorem read_examples :
    read [1, 2, 3, 4, 5] ⟨1⟩ 3 = some ([2, 3, 4], ⟨4⟩) ∧
    read [1, 2, 3] ⟨2⟩ 2 = none ∧
    read [7] ⟨0⟩ 1 = some ([7], ⟨1⟩) := by decide

/-! ## Little endian words -/

def u32 (b0 b1 b2 b3 : Nat) : Nat := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3

theorem u32_is_a_word (b0 b1 b2 b3 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256)
    (h3 : b3 < 256) : u32 b0 b1 b2 b3 < 2 ^ 32 := by
  have e : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [e]
  unfold u32
  omega

theorem u32_low_byte (b0 b1 b2 b3 : Nat) (h0 : b0 < 256) : u32 b0 b1 b2 b3 % 256 = b0 := by
  unfold u32
  omega

/-- The query count as it sits on the wire. -/
theorem u32_query_count : u32 12 0 0 0 = 12 := by decide

/-- The region width the chain reads at offset 64. -/
theorem u32_region_width : u32 37 0 0 0 = 37 := by decide

theorem u32_artifact_length : u32 52 183 1 0 = 112436 := by decide

theorem u32_largest : u32 255 255 255 255 = 4294967295 := by decide

/-- A count read from four bytes at `off`, or nothing. -/
def readU32 (bs : List Nat) (off : Nat) : Option Nat :=
  match slice bs off 4 with
  | some [b0, b1, b2, b3] => some (u32 b0 b1 b2 b3)
  | _ => none

theorem read_u32_examples :
    readU32 [12, 0, 0, 0] 0 = some 12 ∧
    readU32 [0, 37, 0, 0, 0] 1 = some 37 ∧
    readU32 [12, 0, 0] 0 = none ∧
    readU32 [12, 0, 0, 0] 1 = none := by decide

/-- Two words make a field word, low word first. -/
def u64 (lo hi : Nat) : Nat := lo + 4294967296 * hi

theorem u64_is_a_word (lo hi : Nat) (hl : lo < 4294967296) (hh : hi < 4294967296) :
    u64 lo hi < 18446744073709551616 := by
  unfold u64
  omega

/-! ## Canonical field words -/

def p : Nat := 18446744069414584321

theorem p_is_goldilocks : p = 2 ^ 64 - 2 ^ 32 + 1 := by decide

/-- The reader refuses a word at or above the modulus. -/
def canonical (x : Nat) : Prop := x < p

instance (x : Nat) : Decidable (canonical x) := Nat.decLt x p

theorem p_minus_one_is_canonical : canonical (p - 1) := by decide

theorem p_is_not_canonical : ¬ canonical p := by decide

theorem the_largest_word_is_not_canonical : ¬ canonical (2 ^ 64 - 1) := by decide

theorem zero_is_canonical : canonical 0 := by decide

/-- The bytes of `p` on the wire: 01 00 00 00 ff ff ff ff. -/
theorem the_bytes_of_p : u64 (u32 1 0 0 0) (u32 255 255 255 255) = p := by decide

theorem the_bytes_of_p_are_refused : ¬ canonical (u64 (u32 1 0 0 0) (u32 255 255 255 255)) := by
  decide

theorem the_bytes_below_p_are_accepted : canonical (u64 (u32 0 0 0 0) (u32 255 255 255 255)) := by
  decide

/-- One residue, two words: `1` and `1 + p` both fit in 64 bits. Only the first is canonical. -/
theorem a_non_canonical_word_aliases_a_canonical_one :
    (1 + p) % p = 1 % p ∧ 1 + p < 2 ^ 64 ∧ canonical 1 ∧ ¬ canonical (1 + p) := by decide

theorem canonical_is_below_the_word_size (x : Nat) (h : canonical x) : x < 2 ^ 64 := by
  have e : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have hp : p = 18446744069414584321 := rfl
  rw [e]
  unfold canonical at h
  rw [hp] at h
  omega

end Shield.Wire
