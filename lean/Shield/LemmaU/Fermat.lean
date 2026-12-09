-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Prime

/-!
# The little theorem of Fermat

`bsum n x j` is the sum of C(n, k) x^k for k < j; the binomial theorem is
(x + 1)^n = bsum n x (n + 1). For a prime r every middle coefficient is a
multiple of r, so (x + 1)^r = x^r + 1 modulo r, and by induction
x^r = x modulo r (`fermat`); for x not a multiple of r, x^(r-1) = 1
(`fermat_unit`).
-/

namespace Shield.Prime

def bsum (n x : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => bsum n x j + choose n j * x ^ j

theorem bsum_pascal (n x : Nat) : ∀ j, bsum (n + 1) x (j + 1) = bsum n x (j + 1) + x * bsum n x j
  | 0 => by simp [bsum, choose_zero_right]
  | j + 1 => by
    have e1 : bsum (n + 1) x (j + 2) = bsum (n + 1) x (j + 1) + choose (n + 1) (j + 1) * x ^ (j + 1) := rfl
    have e2 : bsum n x (j + 2) = bsum n x (j + 1) + choose n (j + 1) * x ^ (j + 1) := rfl
    have e3 : x * bsum n x (j + 1) = x * bsum n x j + choose n j * x ^ (j + 1) := by
      show x * (bsum n x j + choose n j * x ^ j) = _
      rw [Nat.mul_add, Nat.pow_succ, Nat.mul_comm (x ^ j) x, Nat.mul_left_comm]
    rw [e1, e2, bsum_pascal n x j, choose_succ_succ, e3, Nat.add_mul]
    generalize bsum n x (j + 1) = T
    generalize x * bsum n x j = S
    generalize choose n j * x ^ (j + 1) = A
    generalize choose n (j + 1) * x ^ (j + 1) = B
    omega

theorem binomial (x : Nat) : ∀ n, (x + 1) ^ n = bsum n x (n + 1)
  | 0 => by simp [bsum, choose_zero_right]
  | n + 1 => by
    rw [bsum_pascal, bsum, choose_eq_zero n (n + 1) (by omega), Nat.zero_mul, Nat.add_zero, ← binomial x n,
      Nat.pow_succ]
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    exact Nat.add_comm _ _

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by rw [choose_succ_succ, choose_self n, choose_eq_zero n (n + 1) (by omega)]

theorem bsum_mod {r : Nat} (hr : IsPrime r) (x : Nat) : ∀ j, 1 ≤ j → j ≤ r → bsum r x j % r = 1 % r
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => by simp [bsum, choose_zero_right]
  | j + 2, _, hj => by
    rw [bsum, Nat.add_mod, bsum_mod hr x (j + 1) (by omega) (by omega)]
    obtain ⟨c, hc⟩ := prime_dvd_choose hr (k := j + 1) (by omega) (by omega)
    rw [hc, Nat.mul_assoc, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]

theorem freshman {r : Nat} (hr : IsPrime r) (x : Nat) : (x + 1) ^ r % r = (x ^ r + 1) % r := by
  have h2 := hr.1
  rw [binomial x r, bsum, choose_self, Nat.one_mul, Nat.add_mod, bsum_mod hr x r (by omega) (Nat.le_refl r),
    Nat.add_comm (x ^ r) 1, Nat.add_mod 1 (x ^ r)]

theorem fermat {r : Nat} (hr : IsPrime r) : ∀ x, x ^ r % r = x % r
  | 0 => by rw [Nat.zero_pow (by have := hr.1; omega)]
  | x + 1 => by rw [freshman hr, Nat.add_mod, fermat hr x, ← Nat.add_mod]

theorem dvd_sub_mod' (r n : Nat) : r ∣ n - n % r := by
  have h := Nat.div_add_mod n r
  have e : n - n % r = r * (n / r) := by
    generalize r * (n / r) = Q at h
    omega
  rw [e]
  exact Nat.dvd_mul_right r _

theorem fermat_unit {r x : Nat} (hr : IsPrime r) (hx : ¬ r ∣ x) : x ^ (r - 1) % r = 1 := by
  have h2 := hr.1
  have hf := fermat hr x
  have hx0 : 0 < x := Nat.pos_of_ne_zero (fun h => hx (h ▸ Nat.dvd_zero r))
  have hy : 0 < x ^ (r - 1) := Nat.pos_pow_of_pos _ hx0
  rw [show r = (r - 1) + 1 by omega, Nat.pow_succ, show (r - 1) + 1 = r by omega] at hf
  -- r divides x^(r-1) x - x = x (x^(r-1) - 1)
  have hd : r ∣ x * (x ^ (r - 1) - 1) := by
    have a1 := dvd_sub_mod' r (x ^ (r - 1) * x)
    have a2 := dvd_sub_mod' r x
    have hle : x ≤ x ^ (r - 1) * x := Nat.le_mul_of_pos_left x hy
    have hml : x % r ≤ x := Nat.mod_le x r
    have e : x * (x ^ (r - 1) - 1) = (x ^ (r - 1) * x - x ^ (r - 1) * x % r) - (x - x % r) := by
      rw [Nat.mul_sub_one, Nat.mul_comm x, hf]
      generalize x ^ (r - 1) * x = P at hle ⊢
      omega
    rw [e]
    have hle2 : x - x % r ≤ x ^ (r - 1) * x - x ^ (r - 1) * x % r := by
      rw [hf]; omega
    exact Nat.dvd_sub hle2 a1 a2
  rcases prime_dvd_mul hr hd with h | h
  · exact absurd h hx
  · have hm := Nat.mod_eq_zero_of_dvd h
    have h1 : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
    have := Nat.add_mod (x ^ (r - 1) - 1) 1 r
    rw [Nat.sub_add_cancel hy, hm, h1, Nat.zero_add, h1] at this
    exact this

end Shield.Prime
