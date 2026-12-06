-- NONOS Operating System (AGPL-3.0-or-later)
import Shield.Canon.Words
/-!
How the on-chain reader takes field elements and digests out of 32-byte words,
following StarkProofReader.sol and StarkMerkle.trunc. A word is a `Nat` below
`2^256`, an element is eight little-endian bytes read from the top of a word,
and a digest is the top 24 bytes with the low eight zeroed.
-/

namespace Shield.Canon

/-! ## Byte swap -/

/-- the value whose little-endian bytes are the big-endian bytes of `x` -/
def swap64 (x : Nat) : Nat := readLE (bytesBE x)

theorem swap64_reads_the_reversed_bytes (x : Nat) : swap64 x = readLE (bytesLE x).reverse := rfl

theorem swap64_of_one : swap64 1 = 72057594037927936 := by decide

theorem swap64_of_the_top_byte : swap64 72057594037927936 = 1 := by decide

theorem swap64_of_a_sample : swap64 112436 = 3798505910221930496 := by decide

theorem swap64_twice_on_a_sample : swap64 (swap64 112436) = 112436 := by decide

theorem swap64_of_zero : swap64 0 = 0 := by decide

theorem swap64_of_all_ones : swap64 18446744073709551615 = 18446744073709551615 := by decide

theorem swap64_twice_on_the_prime :
    swap64 (swap64 18446744069414584321) = 18446744069414584321 := by
  decide

/-- an element as the reader takes it: the top eight bytes, little endian -/
def element (w : Nat) : Nat := swap64 (top64 w)

theorem element_of_seven_in_the_first_byte : element (7 * 2 ^ 248) = 7 := by decide

theorem element_of_a_placed_sample : element (swap64 112436 * 2 ^ 192) = 112436 := by decide

theorem element_ignores_the_low_bytes : element (7 * 2 ^ 248 + 2 ^ 192 - 1) = 7 := by decide

theorem element_reads_the_shifted_swap (x : Nat) : element (x * 2 ^ 192) = swap64 x := by
  unfold element
  rw [top64_reads_back_a_shifted_value]

/-! ## Digest truncation -/

/-- keep the top 24 bytes of a 32-byte word and zero the low eight -/
def trunc (h : Nat) : Nat := h / 2 ^ 64 * 2 ^ 64

theorem trunc_clears_the_low_bytes (h : Nat) : trunc h % 2 ^ 64 = 0 := by
  unfold trunc
  exact Nat.mul_mod_left (h / 2 ^ 64) (2 ^ 64)

theorem trunc_low64_is_zero (h : Nat) : low64 (trunc h) = 0 := trunc_clears_the_low_bytes h

theorem trunc_is_idempotent (h : Nat) : trunc (trunc h) = trunc h := by
  unfold trunc
  rw [Nat.mul_div_cancel (h / 2 ^ 64) (by decide : 0 < 2 ^ 64)]

theorem trunc_is_below (h : Nat) : trunc h ≤ h := Nat.div_mul_le_self h (2 ^ 64)

theorem trunc_and_low64_rebuild_the_word (h : Nat) : trunc h + low64 h = h := by
  unfold trunc low64
  rw [Nat.mul_comm]
  exact Nat.div_add_mod h (2 ^ 64)

theorem agreeing_top_bytes_truncate_equally (h g : Nat) (e : h / 2 ^ 64 = g / 2 ^ 64) :
    trunc h = trunc g := by
  unfold trunc
  rw [e]

theorem equal_truncations_agree_on_the_top_bytes (h g : Nat) (e : trunc h = trunc g) :
    h / 2 ^ 64 = g / 2 ^ 64 :=
  calc h / 2 ^ 64 = trunc h / 2 ^ 64 := (Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 64)).symm
    _ = trunc g / 2 ^ 64 := by rw [e]
    _ = g / 2 ^ 64 := Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 64)

theorem trunc_of_the_full_word : trunc (2 ^ 256 - 1) = 2 ^ 256 - 2 ^ 64 := by decide

theorem trunc_of_a_low_value : trunc (2 ^ 64 - 1) = 0 := by decide

/-- two words differing only in the low eight bytes are the same digest -/
theorem the_low_bytes_are_invisible : trunc (2 ^ 200 + 5) = trunc (2 ^ 200 + 2 ^ 63) := by decide

/-! ## Canonical elements -/

def p : Nat := 18446744069414584321

theorem p_is_goldilocks : p = 2 ^ 64 - 2 ^ 32 + 1 := by decide

def canonical (x : Nat) : Prop := x < p

instance (x : Nat) : Decidable (canonical x) := by
  unfold canonical; infer_instance

theorem the_largest_element_is_canonical : canonical (p - 1) := by decide

theorem the_modulus_is_not_canonical : ¬ canonical p := by decide

theorem all_ones_is_not_canonical : ¬ canonical (2 ^ 64 - 1) := by decide

theorem zero_is_canonical : canonical 0 := by decide

theorem a_canonical_element_fits_eight_bytes (x : Nat) (h : canonical x) : x < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

theorem a_canonical_element_survives_the_mask (x : Nat) (h : canonical x) : low64 x = x :=
  low64_of_a_small_value x (a_canonical_element_fits_eight_bytes x h)

theorem a_canonical_element_round_trips_its_bytes (x : Nat) (h : canonical x) :
    readLE (bytesLE x) = x := by
  have hx := a_canonical_element_fits_eight_bytes x h
  rw [two_to_64_value] at hx
  exact readLE_bytesLE x hx

theorem non_canonical_count : 2 ^ 64 - p = 4294967295 := by decide

theorem non_canonical_is_rare : 4294967295 * 2 ^ 32 < 2 ^ 64 := by decide

/-- one subtraction of `p` brings any non-canonical 64-bit value into range -/
theorem one_subtraction_canonicalizes (x : Nat) (hx : x < 18446744073709551616)
    (hn : ¬ canonical x) : canonical (x - p) := by
  have hp : p = 18446744069414584321 := rfl
  unfold canonical at hn ⊢
  rw [hp] at hn ⊢
  omega

theorem the_non_canonical_band :
    ∀ x, x < 18446744073709551616 → ¬ canonical x → x - p < 4294967295 := by
  intro x hx hn
  have hp : p = 18446744069414584321 := rfl
  unfold canonical at hn
  rw [hp] at hn ⊢
  omega

theorem a_canonical_reader_refuses_all_ones : decide (canonical (2 ^ 64 - 1)) = false := by
  decide

/-! ## Digest sizes -/

theorem digest_bytes_are_three_elements : 24 = 3 * 8 := by decide

theorem a_digest_has_2_192_values : (2 : Nat) ^ (8 * 24) = 2 ^ 192 := by decide

theorem collision_resistance_is_half : (2 : Nat) ^ 96 * 2 ^ 96 = 2 ^ 192 := by decide

theorem a_full_word_is_eight_more_bytes : (2 : Nat) ^ (8 * 32) = word := by decide

theorem truncation_drops_64_bits : (2 : Nat) ^ 192 * 2 ^ 64 = word := by decide

end Shield.Canon
