-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.Layout
import Shield.Field

/-! The first sections of `Shield.Domain`, which imports this file: the field's limit; the shipped domain; rate. -/

namespace Shield.Domain

open Shield.Layout

/-! ## The field's limit -/

/-- The largest power of two dividing `p - 1`. -/
def twoAdicity : Nat := 32

theorem the_field_has_the_subgroup :
    Shield.Field.p - 1 = 2 ^ 32 * (3 * 5 * 17 * 257 * 65537) := Shield.Field.p_minus_one

theorem the_subgroup_is_two_to_the_adicity : (Shield.Field.p - 1) % 2 ^ twoAdicity = 0 :=
  Shield.Field.two_adicity.1

theorem the_adicity_is_exact : (Shield.Field.p - 1) / 2 ^ twoAdicity % 2 = 1 :=
  Shield.Field.two_adicity.2

/-- No subgroup of order `2^33` exists. -/
theorem no_domain_of_thirty_three : (Shield.Field.p - 1) % 2 ^ 33 ≠ 0 := by decide

/-- A parameter set whose domain the field can hold. -/
def fits (p : Params) : Prop := logDomain p ≤ twoAdicity

instance (p : Params) : Decidable (fits p) :=
  inferInstanceAs (Decidable (logDomain p ≤ 32))

/-- Every domain the field can hold is a subgroup: its order divides `p - 1`. -/
theorem every_fitting_domain_divides (q : Params) (h : fits q) :
    (Shield.Field.p - 1) % 2 ^ logDomain q = 0 := by
  have hl : logDomain q ≤ 32 := h
  have e : 2 ^ 32 = 2 ^ logDomain q * 2 ^ (32 - logDomain q) := by
    rw [← Nat.pow_add 2 (logDomain q) (32 - logDomain q)]
    have s : logDomain q + (32 - logDomain q) = 32 := by omega
    rw [s]
  rw [Shield.Field.p_minus_one, e,
    Nat.mul_assoc (2 ^ logDomain q) (2 ^ (32 - logDomain q)) (3 * 5 * 17 * 257 * 65537)]
  exact Nat.mul_mod_right _ _

/-- The domain order grows with its log, so a smaller log is always a smaller domain. -/
theorem a_smaller_log_is_a_smaller_domain (a b : Nat) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

/-! ## The shipped domain -/

theorem shipped_domain : logDomain shipped = 29 := by decide

theorem shipped_fits : fits shipped := by decide

theorem shipped_domain_divides : (Shield.Field.p - 1) % 2 ^ logDomain shipped = 0 := by decide

theorem shipped_headroom : twoAdicity - logDomain shipped = 3 := by decide

/-! ## Rate -/

/-- The rate is `2^-(1 + extraBlowup)`: the doubling in `logDomain` and the extra blowup. -/
def rateExponent (p : Params) : Nat := 1 + p.extraBlowup

theorem shipped_rate : rateExponent shipped = 8 := by decide

theorem domain_is_bound_plus_rate (p : Params) : logDomain p = logBound p + rateExponent p := by
  unfold logDomain rateExponent
  omega

/-- The blowup FRI sees, as a log. -/
def friLogBlowup (p : Params) : Nat := logDomain p - logBound p

theorem fri_blowup_is_the_rate (p : Params) : friLogBlowup p = rateExponent p := by
  unfold friLogBlowup logDomain rateExponent
  omega

/-- What FRI has left to halve after the blowup is the bound itself. -/
theorem fri_halves_the_bound (p : Params) : logDomain p - friLogBlowup p = logBound p := by
  unfold friLogBlowup logDomain
  omega

theorem shipped_fri_blowup : friLogBlowup shipped = 8 := by decide

theorem the_bound_fits_under_the_domain (p : Params) : logBound p ≤ logDomain p := by
  unfold logDomain
  omega

theorem the_rate_is_at_least_one (p : Params) : 1 ≤ rateExponent p := by
  unfold rateExponent
  omega

end Shield.Domain
