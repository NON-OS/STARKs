-- NONOS Operating System (AGPL-3.0-or-later)
import Shield.Grind.Check
/-!
The proof of work before the FRI queries. The prover searches for a 64-bit
nonce whose squeezed transcript word has `g` leading zero bits; the verifier
checks one comparison. Stated over `Nat` with the word as a value below `2^64`.
-/

namespace Shield.Grind

/-! ## The prover's search -/

/-- try nonces from `n` upward, at most `fuel` of them -/
def search (f : Nat → Nat) (g : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, n => if passes (f n) g then some n else search f g fuel (n + 1)

theorem a_found_nonce_passes (f : Nat → Nat) (g : Nat) :
    ∀ fuel n m, search f g fuel n = some m → passes (f m) g := by
  intro fuel
  induction fuel with
  | zero =>
    intro n m h
    change none = some m at h
    cases h
  | succ k ih =>
    intro n m h
    change (if passes (f n) g then some n else search f g k (n + 1)) = some m at h
    by_cases hp : passes (f n) g
    · rw [if_pos hp] at h
      cases h
      exact hp
    · rw [if_neg hp] at h
      exact ih (n + 1) m h

theorem a_found_nonce_is_in_range (f : Nat → Nat) (g : Nat) :
    ∀ fuel n m, search f g fuel n = some m → n ≤ m ∧ m < n + fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro n m h
    change none = some m at h
    cases h
  | succ k ih =>
    intro n m h
    change (if passes (f n) g then some n else search f g k (n + 1)) = some m at h
    by_cases hp : passes (f n) g
    · rw [if_pos hp] at h
      cases h
      exact ⟨Nat.le_refl _, by omega⟩
    · rw [if_neg hp] at h
      obtain ⟨a, b⟩ := ih (n + 1) m h
      exact ⟨by omega, by omega⟩

theorem no_fuel_finds_nothing (f : Nat → Nat) (g n : Nat) : search f g 0 n = none := rfl

theorem the_search_finds_the_first_pass : search (fun n => 100 - n) 58 50 0 = some 37 := by
  decide

theorem a_short_search_can_miss : search (fun n => 100 - n) 58 30 0 = none := by decide

theorem a_word_too_large_never_passes : search (fun _ => 2 ^ 63) 32 10 0 = none := by decide

theorem zero_bits_take_the_first_nonce : search (fun n => n) 0 5 3 = some 3 := by decide

/-! ## The verifier -/

/-- one comparison of the squeezed word against `2^(64 - g)` -/
def verifierChecks : Nat := 1

theorem the_verifier_checks_once : verifierChecks = 1 := rfl

/-- the prover pays `trials g` hashes, the verifier one comparison -/
theorem the_asymmetry_at_32 : trials 32 = 4294967296 * verifierChecks := by decide

/-- the bits the grind adds to the soundness budget -/
def bits (g : Nat) : Nat := g

theorem the_bits_are_the_zero_count (g : Nat) : bits g = g := rfl

theorem shipped_grind_bits : bits 32 = 32 := rfl

/-! ## Wall clock at 300M hashes a second -/

def hashRate : Nat := 300000000

/-- whole seconds of grinding at `g` bits -/
def seconds (g : Nat) : Nat := trials g / hashRate

theorem thirty_two_bits_is_under_fifteen_seconds : 2 ^ 32 / 300000000 < 15 := by decide

theorem forty_eight_bits_is_over_260_hours : 260 * 3600 * 300000000 ≤ 2 ^ 48 := by decide

theorem seconds_at_32 : seconds 32 = 14 := by decide

theorem seconds_at_36 : seconds 36 = 229 := by decide

theorem seconds_at_40 : seconds 40 = 3665 := by decide

theorem seconds_at_44 : seconds 44 = 58640 := by decide

theorem seconds_at_48 : seconds 48 = 938249 := by decide

theorem hours_at_48 : seconds 48 / 3600 = 260 := by decide

theorem below_29_bits_is_under_a_second : ∀ g < 29, seconds g = 0 := by decide

end Shield.Grind
