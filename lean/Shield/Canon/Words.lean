-- NONOS Operating System (AGPL-3.0-or-later)


/-! The first sections of `Shield.Canon`, which imports this file: words; bytes. -/

namespace Shield.Canon

/-! ## Words -/

def word : Nat := 2 ^ 256

def mask64 : Nat := 2 ^ 64 - 1

/-- the `shr(192, w)` read -/
def top64 (w : Nat) : Nat := w / 2 ^ 192

/-- the `and(w, mask64)` read -/
def low64 (w : Nat) : Nat := w % 2 ^ 64

theorem two_to_64_value : (2 : Nat) ^ 64 = 18446744073709551616 := by decide

theorem mask64_value : mask64 = 18446744073709551615 := by decide

theorem a_word_splits_at_192 : (2 : Nat) ^ 64 * 2 ^ 192 = word := by decide

theorem a_word_is_four_lanes : (2 : Nat) ^ 64 * 2 ^ 64 * 2 ^ 64 * 2 ^ 64 = word := by decide

theorem top64_of_a_word_is_below_two_to_64 (w : Nat) (h : w < word) : top64 w < 2 ^ 64 := by
  unfold top64
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 192), a_word_splits_at_192]
  exact h

theorem low64_is_below_two_to_64 (w : Nat) : low64 w < 2 ^ 64 :=
  Nat.mod_lt w (by decide : 2 ^ 64 > 0)

theorem low64_fits_the_mask (w : Nat) : low64 w ≤ mask64 := by
  have h := low64_is_below_two_to_64 w
  unfold mask64
  omega

theorem top64_reads_back_a_shifted_value (x : Nat) : top64 (x * 2 ^ 192) = x := by
  unfold top64
  exact Nat.mul_div_cancel x (by decide : 0 < 2 ^ 192)

theorem a_shifted_element_is_a_word (x : Nat) (h : x < 2 ^ 64) : x * 2 ^ 192 < word := by
  have hd : x * 2 ^ 192 / 2 ^ 192 < 2 ^ 64 := by
    rw [Nat.mul_div_cancel x (by decide : 0 < 2 ^ 192)]
    exact h
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 192)] at hd
  rw [← a_word_splits_at_192]
  exact hd

/-- the top read and the remainder below it rebuild the word -/
theorem top64_and_the_rest_rebuild_the_word (w : Nat) :
    top64 w * 2 ^ 192 + w % 2 ^ 192 = w := by
  unfold top64
  rw [Nat.mul_comm]
  exact Nat.div_add_mod w (2 ^ 192)

theorem low64_of_a_small_value (x : Nat) (h : x < 2 ^ 64) : low64 x = x := by
  unfold low64
  exact Nat.mod_eq_of_lt h

theorem low64_is_idempotent (w : Nat) : low64 (low64 w) = low64 w := by
  unfold low64
  exact Nat.mod_mod w (2 ^ 64)

theorem top64_of_the_full_word : top64 (2 ^ 256 - 1) = mask64 := by decide

theorem low64_of_the_full_word : low64 (2 ^ 256 - 1) = mask64 := by decide

theorem top64_of_zero : top64 0 = 0 := by decide

/-! ## Bytes -/

/-- eight little-endian bytes, as Header.le64 -/
def bytesLE (x : Nat) : List Nat :=
  [x % 256, x / 256 % 256, x / 65536 % 256, x / 16777216 % 256,
   x / 4294967296 % 256, x / 1099511627776 % 256, x / 281474976710656 % 256,
   x / 72057594037927936 % 256]

def readLE : List Nat → Nat
  | [a, b, c, d, e, f, g, h] =>
    a + 256 * b + 65536 * c + 16777216 * d + 4294967296 * e + 1099511627776 * f +
      281474976710656 * g + 72057594037927936 * h
  | _ => 0

def bytesBE (x : Nat) : List Nat := (bytesLE x).reverse

theorem bytesLE_length (x : Nat) : (bytesLE x).length = 8 := rfl

theorem bytesBE_length (x : Nat) : (bytesBE x).length = 8 := by
  unfold bytesBE
  rw [List.length_reverse, bytesLE_length]

theorem bytesBE_reversed_is_bytesLE (x : Nat) : (bytesBE x).reverse = bytesLE x := by
  unfold bytesBE
  exact List.reverse_reverse (bytesLE x)

theorem readLE_bytesLE (x : Nat) (h : x < 18446744073709551616) : readLE (bytesLE x) = x := by
  simp only [bytesLE, readLE]
  have h0 := Nat.div_add_mod x 256
  have h1 := Nat.div_add_mod (x / 256) 256
  have h2 := Nat.div_add_mod (x / 65536) 256
  have h3 := Nat.div_add_mod (x / 16777216) 256
  have h4 := Nat.div_add_mod (x / 4294967296) 256
  have h5 := Nat.div_add_mod (x / 1099511627776) 256
  have h6 := Nat.div_add_mod (x / 281474976710656) 256
  have e1 : x / 256 / 256 = x / 65536 := Nat.div_div_eq_div_mul x 256 256
  have e2 : x / 65536 / 256 = x / 16777216 := Nat.div_div_eq_div_mul x 65536 256
  have e3 : x / 16777216 / 256 = x / 4294967296 := Nat.div_div_eq_div_mul x 16777216 256
  have e4 : x / 4294967296 / 256 = x / 1099511627776 := Nat.div_div_eq_div_mul x 4294967296 256
  have e5 : x / 1099511627776 / 256 = x / 281474976710656 :=
    Nat.div_div_eq_div_mul x 1099511627776 256
  have e6 : x / 281474976710656 / 256 = x / 72057594037927936 :=
    Nat.div_div_eq_div_mul x 281474976710656 256
  have h7 : x / 72057594037927936 < 256 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    omega
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  rw [e5] at h5
  rw [e6] at h6
  rw [Nat.mod_eq_of_lt h7]
  omega

theorem bytesLE_injective (x y : Nat) (hx : x < 18446744073709551616)
    (hy : y < 18446744073709551616) (h : bytesLE x = bytesLE y) : x = y := by
  have := congrArg readLE h
  rw [readLE_bytesLE x hx, readLE_bytesLE y hy] at this
  exact this

theorem bytesBE_injective (x y : Nat) (hx : x < 18446744073709551616)
    (hy : y < 18446744073709551616) (h : bytesBE x = bytesBE y) : x = y := by
  have e := congrArg List.reverse h
  rw [bytesBE_reversed_is_bytesLE, bytesBE_reversed_is_bytesLE] at e
  exact bytesLE_injective x y hx hy e

theorem bytesLE_of_a_sample : bytesLE 112436 = [52, 183, 1, 0, 0, 0, 0, 0] := by decide

theorem bytesBE_of_a_sample : bytesBE 112436 = [0, 0, 0, 0, 0, 1, 183, 52] := by decide

theorem bytesBE_of_one : bytesBE 1 = [0, 0, 0, 0, 0, 0, 0, 1] := by decide

end Shield.Canon
