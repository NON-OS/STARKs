-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Fermat
import Shield.Field

/-!
# p = 2^64 - 2^32 + 1 is prime

Pocklington with F = 2^32 > √p and the witness 7: 7^((p-1)/2) = -1 mod p
(`Shield.Field.seven_to_half_is_minus_one`). For a prime r dividing p,
7^(p-1) = 1 and, by Fermat, 7^(r-1) = 1 modulo r, so 7^gcd(p-1, r-1) = 1;
if 2^32 did not divide r - 1, that gcd would divide (p-1)/2 and r would
divide 7^((p-1)/2) - 1 = p - 2, and so gcd(p - 2, p) = 1. Hence every prime
factor exceeds 2^32, and a divisor of p strictly between 1 and p would have
one at most 2^32 (`minDiv`). No step decides a proposition classically.
-/

namespace Shield.Prime

open Shield.Field (p powMod powMod_eq seven_to_half_is_minus_one)

theorem pow_mod_base' (a n m : Nat) : (a % m) ^ n % m = a ^ n % m := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

theorem pow_one_mod {a m r : Nat} (hr : 1 < r) (h : a ^ m % r = 1) (q : Nat) : a ^ (m * q) % r = 1 := by
  rw [Nat.pow_mul, ← pow_mod_base', h, Nat.one_pow, Nat.mod_eq_of_lt hr]

/-- a^m = 1 and a^n = 1 modulo r give a^gcd(m, n) = 1. -/
theorem pow_gcd {a r : Nat} (hr : 1 < r) :
    ∀ m n : Nat, a ^ m % r = 1 → a ^ n % r = 1 → a ^ Nat.gcd m n % r = 1 := by
  intro m n
  induction m, n using Nat.gcd.induction with
  | H0 n => intro _ hn; rwa [Nat.gcd_zero_left]
  | H1 m n hm ih =>
    intro ha hb
    rw [Nat.gcd_rec]
    apply ih _ ha
    have e : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
    have h1 := pow_one_mod hr ha (n / m)
    rw [e, Nat.pow_add, Nat.mul_mod, h1, Nat.one_mul, Nat.mod_mod] at hb
    exact hb

/-- g | 2^(k+1) m, m odd, 2^(k+1) not dividing g: then g | 2^k m. -/
theorem dvd_half : ∀ (k g m : Nat), m % 2 = 1 → g ∣ 2 ^ (k + 1) * m → ¬ 2 ^ (k + 1) ∣ g → g ∣ 2 ^ k * m
  | k, g, m, hm, hd, hn => by
    rcases Nat.mod_two_eq_zero_or_one g with he | ho
    · obtain ⟨h, rfl⟩ : ∃ h, g = 2 * h := ⟨g / 2, by omega⟩
      match k with
      | 0 => exact absurd (by simp; exact Nat.dvd_mul_right 2 h) hn
      | k + 1 =>
        have hd' : h ∣ 2 ^ (k + 1) * m := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ (k + 1)) 2, Nat.mul_assoc] at hd
          exact Nat.dvd_of_mul_dvd_mul_left (by decide) hd
        have hn' : ¬ 2 ^ (k + 1) ∣ h := fun hh => hn (by
          rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_dvd_mul_left 2 hh)
        have := dvd_half k h m hm hd' hn'
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        exact Nat.mul_dvd_mul_left 2 this
    · -- g odd: gcd(g, 2) = 1, so g divides the other factor
      have hg : Nat.gcd g 2 = 1 := by
        rw [Nat.gcd_comm, Nat.gcd_rec]
        have : g % 2 = 1 := ho
        rw [this]; rfl
      have e : Nat.gcd (g * (2 ^ k * m)) (2 * (2 ^ k * m)) = 2 ^ k * m := by
        rw [Nat.gcd_mul_right, hg, Nat.one_mul]
      rw [← e]
      refine Nat.dvd_gcd (Nat.dvd_mul_right g _) ?_
      rw [← Nat.mul_assoc, ← Nat.pow_succ']
      exact hd

theorem p_minus_one' : p - 1 = 2 ^ 32 * (2 ^ 32 - 1) := by decide

theorem p_half : (p - 1) / 2 = 2 ^ 31 * (2 ^ 32 - 1) := by decide

theorem p_square : (p - 1) ^ 2 = p * (p - 2) + 1 := by decide

theorem gcd_p_two : Nat.gcd (p - 2) p = 1 := by decide

/-- Every prime factor r of p has 2^32 | r - 1. -/
theorem factor_bound {r : Nat} (hr : IsPrime r) (hrp : r ∣ p) : 2 ^ 32 ∣ r - 1 := by
  have h2 := hr.1
  have hr1 : 1 < r := by omega
  have hmod : ∀ x, x % p % r = x % r := fun x => Nat.mod_mod_of_dvd x hrp
  have half : 7 ^ ((p - 1) / 2) % r = (p - 1) % r := by
    rw [← hmod, seven_to_half_is_minus_one]
  have full : 7 ^ (p - 1) % r = 1 := by
    rw [show p - 1 = (p - 1) / 2 * 2 by decide, Nat.pow_mul, ← pow_mod_base', half, pow_mod_base',
      p_square]
    obtain ⟨c, hc⟩ := hrp
    rw [hc, Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]
  have hnd : ¬ r ∣ 7 := fun h => by
    have : 7 ^ (p - 1) % r = 0 := by
      rw [← pow_mod_base', Nat.mod_eq_zero_of_dvd h, Nat.zero_pow (by decide)]; simp
    omega
  have ferm := fermat_unit hr hnd
  have hg := pow_gcd hr1 (p - 1) (r - 1) full ferm
  by_cases hd : 2 ^ 32 ∣ r - 1
  · exact hd
  · exfalso
    have hgd : Nat.gcd (p - 1) (r - 1) ∣ 2 ^ 31 * (2 ^ 32 - 1) := by
      refine dvd_half 31 _ _ (by decide) ?_ ?_
      · rw [← p_minus_one']; exact Nat.gcd_dvd_left _ _
      · exact fun h => hd (Nat.dvd_trans h (Nat.gcd_dvd_right _ _))
    obtain ⟨q, hq⟩ := hgd
    have h1 : 7 ^ ((p - 1) / 2) % r = 1 := by rw [p_half, hq]; exact pow_one_mod hr1 hg q
    rw [half] at h1
    have hdiv : r ∣ p - 2 := by
      have e : p - 1 = (p - 2) + 1 := by decide
      rw [e, Nat.add_mod, Nat.mod_eq_of_lt hr1] at h1
      apply Nat.dvd_of_mod_eq_zero
      have hlt := Nat.mod_lt (p - 2) (by omega : 0 < r)
      rcases Nat.lt_or_ge ((p - 2) % r + 1) r with hl | hl
      · rw [Nat.mod_eq_of_lt hl] at h1; omega
      · have : (p - 2) % r + 1 = r := by omega
        rw [this, Nat.mod_self] at h1; omega
    have := Nat.le_of_dvd (by decide) (gcd_p_two ▸ Nat.dvd_gcd hdiv hrp)
    omega

/-- The first divisor of n from d on, searching `fuel` more. -/
def firstDiv (n : Nat) : Nat → Nat → Nat
  | 0, _ => n
  | fuel + 1, d => if n % d = 0 then d else firstDiv n fuel (d + 1)

theorem firstDiv_spec (n : Nat) (hn : 2 ≤ n) : ∀ fuel d, 2 ≤ d → n ≤ d + fuel →
    (∀ e, 2 ≤ e → e < d → ¬ e ∣ n) →
    firstDiv n fuel d ∣ n ∧ 2 ≤ firstDiv n fuel d ∧ ∀ e, 2 ≤ e → e < firstDiv n fuel d → ¬ e ∣ n
  | 0, d, _, hb, hmin => ⟨Nat.dvd_refl n, hn, fun e he hlt => hmin e he (by simp [firstDiv] at hlt; omega)⟩
  | fuel + 1, d, hd, hb, hmin => by
    unfold firstDiv
    split
    · rename_i h
      exact ⟨Nat.dvd_of_mod_eq_zero h, hd, hmin⟩
    · rename_i h
      refine firstDiv_spec n hn fuel (d + 1) (by omega) (by omega) fun e he hlt => ?_
      rcases Nat.lt_or_ge e d with hl | hl
      · exact hmin e he hl
      · have : e = d := by omega
        subst this
        exact fun hed => h (Nat.mod_eq_zero_of_dvd hed)

def minDiv (n : Nat) : Nat := firstDiv n n 2

theorem minDiv_prime {n : Nat} (hn : 2 ≤ n) : IsPrime (minDiv n) ∧ minDiv n ∣ n := by
  obtain ⟨hd, h2, hmin⟩ := firstDiv_spec n hn n 2 (Nat.le_refl 2) (by omega) (fun e he hlt => by omega)
  refine ⟨⟨h2, fun e he => ?_⟩, hd⟩
  by_cases e1 : e = 1
  · exact Or.inl e1
  · by_cases er : e = minDiv n
    · exact Or.inr er
    · exfalso
      have hpos : 0 < minDiv n := by show 0 < firstDiv n n 2; omega
      have hle := Nat.le_of_dvd hpos he
      have he0 : e ≠ 0 := fun h => by subst h; have := Nat.eq_zero_of_zero_dvd he; omega
      have er' : e ≠ firstDiv n n 2 := er
      have hle' : e ≤ firstDiv n n 2 := hle
      exact hmin e (by omega) (by omega) (Nat.dvd_trans he hd)

/-- p is prime. -/
theorem p_prime : IsPrime p := by
  refine ⟨by decide, fun d hd => ?_⟩
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases hp : d = p
    · exact Or.inr hp
    · exfalso
      have hp0 : 0 < p := by decide
      have hdle := Nat.le_of_dvd hp0 hd
      have hd0 : d ≠ 0 := fun h => by subst h; have := Nat.eq_zero_of_zero_dvd hd; omega
      obtain ⟨e, he⟩ := hd
      have he2 : 2 ≤ e := by
        match e, he with
        | 0, he => rw [Nat.mul_zero] at he; omega
        | 1, he => rw [Nat.mul_one] at he; exact absurd he.symm hp
        | e + 2, _ => omega
      have bound : (2 ^ 32 + 1) * (2 ^ 32 + 1) > p := by decide
      have hc : ∃ c, 2 ≤ c ∧ c ≤ 2 ^ 32 ∧ c ∣ p := by
        rcases Nat.lt_or_ge (2 ^ 32) d with hdl | hdl
        · rcases Nat.lt_or_ge (2 ^ 32) e with hel | hel
          · exact absurd (he ▸ Nat.mul_le_mul hdl hel) (by omega)
          · exact ⟨e, he2, hel, ⟨d, by rw [he, Nat.mul_comm]⟩⟩
        · exact ⟨d, by omega, hdl, ⟨e, he⟩⟩
      obtain ⟨c, hc2, hcb, hcp⟩ := hc
      obtain ⟨hrp, hrc⟩ := minDiv_prime hc2
      have hr2 := hrp.1
      have hb := factor_bound hrp (Nat.dvd_trans hrc hcp)
      have := Nat.le_of_dvd (by omega) hb
      have := Nat.le_of_dvd (by omega) hrc
      omega

end Shield.Prime
