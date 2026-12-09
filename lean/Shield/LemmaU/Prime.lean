-- NONOS Operating System (AGPL-3.0-or-later)

/-!
# Primes, Euclid, and the binomial coefficients a prime divides

Core only. `IsPrime r`: r is at least 2 and has no divisor but 1 and r.
`prime_dvd_mul` is the lemma of Euclid, from the gcd laws of core.
`prime_dvd_choose`: a prime r divides C(r, k) for 0 < k < r.
-/

namespace Shield.Prime

def IsPrime (r : Nat) : Prop := 2 ≤ r ∧ ∀ d, d ∣ r → d = 1 ∨ d = r

theorem prime_dvd_mul {r a b : Nat} (hr : IsPrime r) (h : r ∣ a * b) : r ∣ a ∨ r ∣ b := by
  rcases hr.2 (Nat.gcd r a) (Nat.gcd_dvd_left r a) with h1 | h1
  · right
    have hg : Nat.gcd (r * b) (a * b) = b := by rw [Nat.gcd_mul_right, h1, Nat.one_mul]
    rw [← hg]
    exact Nat.dvd_gcd (Nat.dvd_mul_right r b) h
  · left
    rw [← h1]
    exact Nat.gcd_dvd_right r a

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero : ∀ n k : Nat, n < k → choose n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    rw [choose_succ_succ, choose_eq_zero n k (by omega), choose_eq_zero n (k + 1) (by omega)]

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by rw [choose_succ_succ, choose_one n, choose_zero_right]; omega

/-- (k + 1) C(n + 1, k + 1) = (n + 1) C(n, k). -/
theorem succ_mul_choose : ∀ n k : Nat, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by rw [choose_succ_succ, choose_zero_succ, choose_zero_succ]; simp
  | n + 1, 0 => by
    rw [choose_succ_succ, choose_one, choose_zero_right]
    omega
  | n + 1, j + 1 => by
    have h1 := succ_mul_choose n j
    have h2 := succ_mul_choose n (j + 1)
    have hD : choose (n + 1) (j + 1) = choose n j + choose n (j + 1) := choose_succ_succ n j
    rw [choose_succ_succ (n + 1) (j + 1)]
    generalize choose (n + 1) (j + 1) = D at h1 hD ⊢
    generalize choose (n + 1) (j + 1 + 1) = E at h2 ⊢
    generalize choose n j = A at h1 hD
    generalize choose n (j + 1) = B at h2 hD
    subst hD
    rw [Nat.mul_add, Nat.succ_mul (j + 1), h1, h2, Nat.succ_mul (n + 1), Nat.mul_add]
    ac_rfl

theorem prime_dvd_choose {r k : Nat} (hr : IsPrime r) (hk : 0 < k) (hkr : k < r) : r ∣ choose r k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have e := succ_mul_choose m j
  have hd : m + 1 ∣ (j + 1) * choose (m + 1) (j + 1) := by rw [e]; exact Nat.dvd_mul_right _ _
  rcases prime_dvd_mul hr hd with h | h
  · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  · exact h

end Shield.Prime
