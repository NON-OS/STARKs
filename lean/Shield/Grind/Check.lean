-- NONOS Operating System (AGPL-3.0-or-later)


/-! The first sections of `Shield.Grind`, which imports this file: the check; counting. -/

namespace Shield.Grind

theorem two_to_64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide

/-- `g` leading zero bits in a 64-bit word is the word being below `2^(64 - g)` -/
def passes (h g : Nat) : Prop := h < 2 ^ (64 - g)

instance (h g : Nat) : Decidable (passes h g) := by
  unfold passes; infer_instance

/-! ## The check -/

theorem every_word_passes_zero_bits (h : Nat) (hh : h < 18446744073709551616) :
    passes h 0 := by
  unfold passes
  show h < 2 ^ 64
  rw [two_to_64]
  exact hh

theorem zero_passes_every_grind : ∀ g < 65, passes 0 g := by decide

theorem a_passing_word_is_a_word (h g : Nat) (hp : passes h g) : h < 2 ^ 64 := by
  unfold passes at hp
  have e : 2 ^ (64 - g) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (Nat.sub_le 64 g)
  exact Nat.lt_of_lt_of_le hp e

theorem one_more_bit_is_harder (h g : Nat) (hp : passes h (g + 1)) : passes h g := by
  unfold passes at hp ⊢
  have e : 2 ^ (64 - (g + 1)) ≤ 2 ^ (64 - g) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.lt_of_lt_of_le hp e

theorem more_bits_is_harder (h a b : Nat) (hab : a ≤ b) (hp : passes h b) : passes h a := by
  unfold passes at hp ⊢
  have e : 2 ^ (64 - b) ≤ 2 ^ (64 - a) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.lt_of_lt_of_le hp e

theorem a_smaller_word_passes_too (h k g : Nat) (hk : k ≤ h) (hp : passes h g) :
    passes k g := by
  unfold passes at hp ⊢
  exact Nat.lt_of_le_of_lt hk hp

/-- a passing word has nothing above its low `64 - g` bits -/
theorem a_passing_word_has_no_high_bits (h g : Nat) (hp : passes h g) : h / 2 ^ (64 - g) = 0 :=
  Nat.div_eq_of_lt hp

theorem thirty_two_bits_concrete : passes 4294967295 32 := by decide

theorem thirty_two_bits_refuses_the_next : ¬ passes 4294967296 32 := by decide

theorem sixty_four_bits_is_zero_only : passes 0 64 ∧ ¬ passes 1 64 := by decide

theorem the_top_word_fails_one_bit : ¬ passes 9223372036854775808 1 := by decide

theorem just_below_the_top_bit_passes_one_bit : passes 9223372036854775807 1 := by decide

/-! ## Counting -/

/-- the passing words at `g` bits -/
def passingWords (g : Nat) : Nat := 2 ^ (64 - g)

theorem passes_iff_below_the_count (h g : Nat) : passes h g ↔ h < passingWords g := Iff.rfl

theorem passing_words_at_32 : passingWords 32 = 4294967296 := by decide

theorem passing_words_at_0 : passingWords 0 = 2 ^ 64 := by decide

theorem passing_words_at_64 : passingWords 64 = 1 := by decide

theorem passing_words_never_vanish : ∀ g < 65, 0 < passingWords g := by decide

theorem passing_words_at_16 : passingWords 16 = 281474976710656 := by decide

theorem every_bit_halves_the_passing_words (g : Nat) (hg : g < 64) :
    passingWords g = 2 * passingWords (g + 1) := by
  unfold passingWords
  have s : 64 - g = 64 - (g + 1) + 1 := by omega
  have e : 2 ^ (64 - (g + 1) + 1) = 2 ^ (64 - (g + 1)) * 2 := rfl
  rw [s, e, Nat.mul_comm]

theorem every_bit_halves_concrete : ∀ g < 64, passingWords g = 2 * passingWords (g + 1) := by
  decide

theorem zero_bits_is_any_word (h : Nat) : passes h 0 ↔ h < 2 ^ 64 := Iff.rfl

theorem sixty_four_bits_is_the_zero_word (h : Nat) : passes h 64 ↔ h = 0 := by
  unfold passes
  show h < 1 ↔ h = 0
  constructor
  · intro a
    omega
  · intro a
    omega

/-- expected hashes before a pass -/
def trials (g : Nat) : Nat := 2 ^ g

theorem trials_times_passing_is_every_word :
    ∀ g < 65, trials g * passingWords g = 18446744073709551616 := by decide

theorem trials_times_passing_is_two_to_64 (g : Nat) (hg : g ≤ 64) :
    trials g * passingWords g = 2 ^ 64 := by
  unfold trials passingWords
  have s : g + (64 - g) = 64 := by omega
  rw [← Nat.pow_add, s]

theorem one_more_bit_doubles_the_work (g : Nat) : trials (g + 1) = 2 * trials g := by
  have e : trials (g + 1) = trials g * 2 := rfl
  rw [e, Nat.mul_comm]

theorem trials_are_monotone (a b : Nat) (h : a ≤ b) : trials a ≤ trials b :=
  Nat.pow_le_pow_right (by decide) h

theorem trials_at_32 : trials 32 = 4294967296 := by decide

theorem trials_at_0 : trials 0 = 1 := by decide

/-- at the shipped 32 bits the search space and the passing set are the same size -/
theorem thirty_two_bits_splits_the_word_evenly : trials 32 = passingWords 32 := by decide

end Shield.Grind
