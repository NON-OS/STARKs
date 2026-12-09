-- NONOS Operating System (AGPL-3.0-or-later)

/-!
# 2 is not a cube modulo p

The one field fact Lemma U leaves on paper rests on X^3 - 2 being
irreducible over F_p, p = 2^64 - 2^32 + 1. As p = 1 mod 3, a cubic
X^3 - a has a root in F_p exactly when a^((p-1)/3) = 1 (paper: F_p* is
cyclic). Here the kernel computes 2^((p-1)/3) mod p = 2^32 - 1 by a
square-and-multiply that is proved to be `b ^ e % m`.
-/

namespace Shield.LemmaU

/-- The Goldilocks prime. -/
def goldilocks : Nat := 18446744069414584321

theorem pow_mod_base (a m : Nat) : ∀ k, (a % m) ^ k % m = a ^ k % m
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, pow_mod_base a m k, Nat.mod_mod, ← Nat.mul_mod]

/-- b^e mod m, reading at most `fuel` bits of e. -/
def powMod (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
    if e = 0 then 1 % m
    else
      let r := powMod m fuel (b * b % m) (e / 2)
      if e % 2 = 1 then b % m * r % m else r

theorem powMod_eq (m : Nat) : ∀ (fuel b e : Nat), e < 2 ^ fuel → powMod m fuel b e = b ^ e % m
  | 0, b, e, h => by
    have : e = 0 := by simp at h; omega
    subst this; simp [powMod]
  | fuel + 1, b, e, h => by
    unfold powMod
    by_cases he : e = 0
    · subst he; simp
    · have hh : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at h; omega
      have ih := powMod_eq m fuel (b * b % m) (e / 2) hh
      simp only [he, if_false, ih]
      have split : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      have sq : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        rw [pow_mod_base, Nat.pow_mul, Nat.pow_two]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, if_true, sq]
        conv => rhs; rw [split, hodd, Nat.pow_succ, Nat.mul_comm, Nat.mul_mod]
      · have h0 : e % 2 = 0 := by omega
        simp only [hodd, if_false, sq]
        conv => rhs; rw [split, h0, Nat.add_zero]

theorem goldilocks_mod_three : goldilocks % 3 = 1 := by decide

/-- 2^((p-1)/3) mod p, computed: 2^32 - 1, not 1. -/
theorem two_pow_third : powMod goldilocks 64 2 ((goldilocks - 1) / 3) = 2 ^ 32 - 1 := by decide

/-- 2 is not a cube modulo p: 2^((p-1)/3) mod p is not 1. -/
theorem two_not_a_cube : 2 ^ ((goldilocks - 1) / 3) % goldilocks ≠ 1 := by
  rw [← powMod_eq goldilocks 64 2 _ (by decide), two_pow_third]
  decide

end Shield.LemmaU
