-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.Field

/-!
# 2 is not a cube modulo p

The field step under Lemma U rests on X^3 - 2 having no root in F_p,
p = 2^64 - 2^32 + 1. As p = 1 mod 3, a cubic X^3 - a has a root in F_p
exactly when a^((p-1)/3) = 1 (on paper: F_p* is cyclic, and p is prime,
which `Shield.Field` states but does not prove). Here the kernel computes
2^((p-1)/3) mod p = 2^32 - 1 through `Shield.Field.powMod`, proved to be
`b ^ e % m` by `Shield.Field.powMod_eq`.
-/

namespace Shield.LemmaU

open Shield.Field (p powMod powMod_eq)

theorem p_mod_three : p % 3 = 1 := by decide

set_option maxRecDepth 100000 in
/-- 2^((p-1)/3) mod p, computed: 2^32 - 1, not 1. -/
theorem two_pow_third : powMod 64 2 ((p - 1) / 3) p = 2 ^ 32 - 1 := by decide

/-- 2 is not a cube modulo p: 2^((p-1)/3) mod p is not 1. -/
theorem two_not_a_cube : 2 ^ ((p - 1) / 3) % p ≠ 1 := by
  rw [← powMod_eq 64 2 _ p (by decide), two_pow_third]
  decide

end Shield.LemmaU
