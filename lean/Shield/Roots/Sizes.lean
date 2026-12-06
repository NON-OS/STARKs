-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.Field

/-! The first sections of `Shield.Roots`, which imports this file: sizes; the generator; the root of order 2^32; the shipped domain's root; the fold's inverses. -/

namespace Shield.Roots

open Shield.Field (p powMod powMod_eq)

/-- The multiplicative generator the roots are drawn from. -/
def generator : Nat := 7

/-- A root of order `2^32`, `7 ^ ((p - 1) / 2^32)`. -/
def omega32 : Nat := 1753635133440165772

/-- The shipped domain's root, of order `2^29`. -/
def omega29 : Nat := 16116352524544190054

/-- The fold's inverse of two. -/
def inv2 : Nat := 9223372034707292161

/-- The fold's inverse of seven. -/
def inv7 : Nat := 2635249152773512046

/-! ## Sizes -/

theorem two_to_the_twenty_nine : 2 ^ 29 = 536870912 := by decide

theorem two_to_the_thirty_two : 2 ^ 32 = 4294967296 := by decide

theorem two_to_the_thirty_one : 2 ^ 31 = 2147483648 := by decide

theorem two_to_the_twenty_eight : 2 ^ 28 = 268435456 := by decide

theorem roots_are_field_elements : omega32 < p ∧ omega29 < p ∧ inv2 < p ∧ inv7 < p := by
  decide

theorem exponents_fit_the_fuel :
    2 ^ 32 < 2 ^ 64 ∧ 2 ^ 31 < 2 ^ 64 ∧ 2 ^ 29 < 2 ^ 64 ∧ 2 ^ 28 < 2 ^ 64 ∧
      p - 1 < 2 ^ 64 ∧ p - 2 < 2 ^ 64 := by
  decide

/-! ## The generator -/

set_option maxRecDepth 100000 in
theorem fermat_powMod : powMod 64 generator (p - 1) p = 1 := by decide

theorem fermat : generator ^ (p - 1) % p = 1 :=
  (powMod_eq 64 generator (p - 1) p (by decide)).symm.trans fermat_powMod

set_option maxRecDepth 100000 in
theorem omega32_from_generator_powMod : powMod 64 generator ((p - 1) / 2 ^ 32) p = omega32 := by
  decide

/-- `omega32` is the generator raised to the odd part of `p - 1`. -/
theorem omega32_from_generator : generator ^ ((p - 1) / 2 ^ 32) % p = omega32 :=
  (powMod_eq 64 generator ((p - 1) / 2 ^ 32) p (by decide)).symm.trans
    omega32_from_generator_powMod

set_option maxRecDepth 100000 in
theorem omega29_from_generator_powMod : powMod 64 generator ((p - 1) / 2 ^ 29) p = omega29 := by
  decide

theorem omega29_from_generator : generator ^ ((p - 1) / 2 ^ 29) % p = omega29 :=
  (powMod_eq 64 generator ((p - 1) / 2 ^ 29) p (by decide)).symm.trans
    omega29_from_generator_powMod

/-! ## The root of order 2^32 -/

set_option maxRecDepth 100000 in
theorem omega32_full_powMod : powMod 64 omega32 (2 ^ 32) p = 1 := by decide

theorem omega32_full : omega32 ^ (2 ^ 32) % p = 1 :=
  (powMod_eq 64 omega32 (2 ^ 32) p (by decide)).symm.trans omega32_full_powMod

set_option maxRecDepth 100000 in
theorem omega32_half_powMod : powMod 64 omega32 (2 ^ 31) p = p - 1 := by decide

theorem omega32_half : omega32 ^ (2 ^ 31) % p = p - 1 :=
  (powMod_eq 64 omega32 (2 ^ 31) p (by decide)).symm.trans omega32_half_powMod

set_option maxRecDepth 100000 in
/-- A quarter of the way round is `2^48`, the square root of `-1` the radix-four butterfly uses. -/
theorem omega32_quarter_powMod : powMod 64 omega32 (2 ^ 30) p = 2 ^ 48 := by decide

theorem omega32_quarter : omega32 ^ (2 ^ 30) % p = 2 ^ 48 :=
  (powMod_eq 64 omega32 (2 ^ 30) p (by decide)).symm.trans omega32_quarter_powMod

theorem two_to_the_forty_eight_squared : 2 ^ 48 * 2 ^ 48 % p = p - 1 := by decide

/-! ## The shipped domain's root -/

set_option maxRecDepth 100000 in
theorem omega32_to_the_eighth_powMod : powMod 64 omega32 8 p = omega29 := by decide

/-- `omega29` is `omega32 ^ 8`, so both domains share one generator. -/
theorem omega32_to_the_eighth : omega32 ^ 8 % p = omega29 :=
  (powMod_eq 64 omega32 8 p (by decide)).symm.trans omega32_to_the_eighth_powMod

set_option maxRecDepth 100000 in
theorem omega29_full_powMod : powMod 64 omega29 (2 ^ 29) p = 1 := by decide

theorem omega29_full : omega29 ^ (2 ^ 29) % p = 1 :=
  (powMod_eq 64 omega29 (2 ^ 29) p (by decide)).symm.trans omega29_full_powMod

set_option maxRecDepth 100000 in
theorem omega29_half_powMod : powMod 64 omega29 (2 ^ 28) p = p - 1 := by decide

theorem omega29_half : omega29 ^ (2 ^ 28) % p = p - 1 :=
  (powMod_eq 64 omega29 (2 ^ 28) p (by decide)).symm.trans omega29_half_powMod

set_option maxRecDepth 100000 in
theorem omega29_quarter_powMod : powMod 64 omega29 (2 ^ 27) p = 2 ^ 48 := by decide

theorem omega29_quarter : omega29 ^ (2 ^ 27) % p = 2 ^ 48 :=
  (powMod_eq 64 omega29 (2 ^ 27) p (by decide)).symm.trans omega29_quarter_powMod

/-! ## The fold's inverses -/

theorem inv2_times_two : 2 * inv2 % p = 1 := by decide

theorem inv7_times_seven : 7 * inv7 % p = 1 := by decide

theorem inv2_is_the_field_constant : inv2 = Shield.Field.inv2 := rfl

set_option maxRecDepth 100000 in
theorem inv2_by_fermat_powMod : powMod 64 2 (p - 2) p = inv2 := by decide

theorem inv2_by_fermat : 2 ^ (p - 2) % p = inv2 :=
  (powMod_eq 64 2 (p - 2) p (by decide)).symm.trans inv2_by_fermat_powMod

set_option maxRecDepth 100000 in
theorem inv7_by_fermat_powMod : powMod 64 7 (p - 2) p = inv7 := by decide

theorem inv7_by_fermat : 7 ^ (p - 2) % p = inv7 :=
  (powMod_eq 64 7 (p - 2) p (by decide)).symm.trans inv7_by_fermat_powMod

end Shield.Roots
