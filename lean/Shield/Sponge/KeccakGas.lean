-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.Transcript

/-! The first declarations of `Shield.Sponge`, which imports this file: `keccakGas` to `the_composition_coefficients_are_1520`. -/

namespace Shield.Sponge

open Shield.Transcript (Event Kind kind)

/-! keccak gas -/

/-- 30 gas a call and 6 for every 32-byte word started -/
def keccakGas (bytes : Nat) : Nat := 30 + 6 * ((bytes + 31) / 32)

def words (bytes : Nat) : Nat := (bytes + 31) / 32

theorem keccak_gas_counts_words (b : Nat) : keccakGas b = 30 + 6 * words b := rfl

theorem keccak_gas_41 : keccakGas 41 = 42 := by decide
theorem keccak_gas_57 : keccakGas 57 = 42 := by decide
theorem keccak_gas_33 : keccakGas 33 = 42 := by decide
theorem keccak_gas_136 : keccakGas 136 = 60 := by decide
theorem keccak_gas_0 : keccakGas 0 = 30 := by decide
theorem keccak_gas_32 : keccakGas 32 = 36 := by decide

theorem keccak_gas_is_monotone (a b : Nat) (h : a ≤ b) : keccakGas a ≤ keccakGas b := by
  unfold keccakGas
  omega

theorem keccak_gas_is_at_least_30 (b : Nat) : 30 ≤ keccakGas b := by
  unfold keccakGas
  omega

theorem another_word_is_six_gas (b : Nat) : keccakGas (b + 32) = keccakGas b + 6 := by
  unfold keccakGas
  omega

theorem two_words_cost_42 (b : Nat) (h1 : 33 ≤ b) (h2 : b ≤ 64) : keccakGas b = 42 := by
  unfold keccakGas
  omega

theorem one_word_costs_36 (b : Nat) (h1 : 1 ≤ b) (h2 : b ≤ 32) : keccakGas b = 36 := by
  unfold keccakGas
  omega

/-! what one call hashes -/

def tagBytes : Nat := 1
def stateBytes : Nat := 32
def limbBytes : Nat := 8
def digestBytes : Nat := 24

/-- tag 0x02, the state, one little-endian limb -/
def absorbElementBytes : Nat := tagBytes + stateBytes + limbBytes

/-- tag, the state, a 24-byte digest -/
def absorbDigestBytes : Nat := tagBytes + stateBytes + digestBytes

/-- tag and the state -/
def squeezeBytes : Nat := tagBytes + stateBytes

theorem an_element_absorb_hashes_41_bytes : absorbElementBytes = 41 := by decide
theorem a_digest_absorb_hashes_57_bytes : absorbDigestBytes = 57 := by decide
theorem a_squeeze_hashes_33_bytes : squeezeBytes = 33 := by decide

theorem every_call_is_two_words :
    words absorbElementBytes = 2 ∧ words absorbDigestBytes = 2 ∧ words squeezeBytes = 2 := by
  decide

theorem every_call_costs_42 :
    keccakGas absorbElementBytes = 42 ∧ keccakGas absorbDigestBytes = 42 ∧
    keccakGas squeezeBytes = 42 := by decide

/-- the tag byte is what pushes a squeeze into a second word -/
theorem the_tag_costs_a_word : keccakGas squeezeBytes = keccakGas stateBytes + 6 := by decide

theorem a_digest_leaves_seven_bytes_of_the_second_word : 2 * 32 - absorbDigestBytes = 7 := by
  decide

/-! the limb -/

/-- a field element as eight little-endian bytes -/
def le8 (x : Nat) : List Nat :=
  [x % 256, x / 256 % 256, x / 65536 % 256, x / 16777216 % 256, x / 4294967296 % 256,
   x / 1099511627776 % 256, x / 281474976710656 % 256, x / 72057594037927936 % 256]

def unle : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * unle bs

theorem a_limb_is_eight_bytes (x : Nat) : (le8 x).length = 8 := rfl

theorem the_limb_is_the_limb_width : limbBytes = 8 := rfl

theorem one_is_little_endian : le8 1 = [1, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem the_largest_element_bytes :
    le8 18446744069414584320 = [0, 0, 0, 0, 255, 255, 255, 255] := by decide

theorem the_largest_element_round_trips :
    unle (le8 18446744069414584320) = 18446744069414584320 := by decide

theorem the_largest_u64_round_trips : unle (le8 (2 ^ 64 - 1)) = 2 ^ 64 - 1 := by decide

/-! calls per event -/

/-- keccak calls at the shipped shape -/
def calls : Event → Nat
  | .publics => 32
  | .traceRoot => 1
  | .beta => 1
  | .gamma => 1
  | .permRoot => 1
  | .compCoeffs => 1520
  | .compRoot => 1
  | .z => 2
  | .frame => 164
  | .claims => 238
  | .deepCoeffs => 404
  | .deepRoot => 1
  | .consIndex => 12
  | .friRoot _ => 1
  | .friBeta _ => 2
  | .finalPoly => 1024
  | .nonce => 1
  | .friIndex => 12

/-- 760 extension coefficients, two squeezes each -/
theorem composition_coefficients : calls .compCoeffs = 2 * 760 := by decide

/-- 82 frame elements, two limbs each -/
theorem frame_elements : calls .frame = 2 * 82 := by decide

theorem deep_coefficients : calls .deepCoeffs = 2 * 202 := by decide

theorem final_polynomial : calls .finalPoly = 2 * 512 := by decide

theorem z_is_one_extension_element : calls .z = 2 := by decide

theorem a_fri_layer_costs_three (m : Nat) : calls (.friRoot m) + calls (.friBeta m) = 3 := rfl

theorem every_main_event_hashes : ∀ e ∈ Transcript.main, 0 < calls e := by decide

theorem every_fri_event_hashes : ∀ e ∈ Transcript.fri, 0 < calls e := by decide

/-- the composition coefficients are drawn and never read by a query, and still cost a squeeze
each -/
theorem the_composition_coefficients_are_1520 : calls .compCoeffs = 1520 := rfl

end Shield.Sponge
