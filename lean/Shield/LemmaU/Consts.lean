-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Conj
import Shield.T1

/-!
# The constants the Lemma U chain takes from the code

Each `def name : Nat := v` line below is read by
`t1lab/tests/lean_lemma_u.rs` and compared with the value the stark8 code
uses, so a change on either side fails the test. Each theorem ties the
same number to the Lean object the proofs use, so a value here that is not
the one the proofs are about fails `lake build`.
-/

namespace Shield.LemmaU.Consts

open Shield.Field (p powMod)

def prime : Nat := 18446744069414584321
def nonResidue : Nat := 2
def witness : Nat := 7
def gVal : Nat := 455906449640507599
def logOrder : Nat := 11
def logN : Nat := 11
def outOfDomain : Nat := 6
def margin : Nat := 7
def gCols : Nat := 3

/-- The field of every proof is F_p with this p, and p is prime. -/
theorem prime_is : prime = p := by decide
theorem prime_prime : Shield.Prime.IsPrime prime := prime_is ▸ Shield.Prime.p_prime

/-- The cubic extension is F_p[t]/(t^3 - 2), and 2 is not a cube. -/
theorem nonResidue_is : two.val = nonResidue := rfl
theorem nonResidue_no_cube : ∀ y : Fin p, cube Fp y ≠ two := two_no_cube

/-- g = 7^((p - 1)/2^11), of order exactly 2^11. -/
theorem g_is : gT.val = gVal := rfl
set_option maxRecDepth 100000 in
theorem g_root : witness ^ ((prime - 1) / 2 ^ logOrder) % prime = gVal := by
  rw [← Shield.Field.powMod_eq 64 _ _ _ (by decide)]
  decide
theorem g_order : powMod 64 gVal (2 ^ logOrder) prime = 1 ∧
    powMod 64 gVal (2 ^ (logOrder - 1)) prime ≠ 1 := by decide

/-- n = 2^logN is the trace length of the T1 set. -/
theorem logN_is : logN = Shield.T1.logRows := rfl

/-- The trace bound: the view at z and g z adds outOfDomain values to the
s at the queries, and the margin is above it. -/
theorem bound_is (xs : List (Fin p)) (hx : xs.Pairwise (· ≠ ·))
    (z : E3 (Fin p)) (hz : ¬ (z.x1 = Fp.zero ∧ z.x2 = Fp.zero))
    (Z : List (Fin p)) (hZx : ∀ x ∈ xs, evalP Fp x Z ≠ Fp.zero)
    (hZz : evK Fp two z Z ≠ zero3 Fp two) (hZw : evK Fp two (scale Fp gT z) Z ≠ zero3 Fp two) (r : Nat) :
    (∀ vs : List (Fin p), vs.length = xs.length →
      ∀ ts : List (List (Fin p)), ts.length = 2 →
      ∃ g : List (Fin p), g.length ≤ r ∧ (∀ q ∈ xs.zip vs, evalP Fp q.1 (mulP Fp Z g) = q.2) ∧
        ∀ q ∈ [mz Fp two z, mz Fp two (scale Fp gT z)].zip ts, CongM Fp (monic Fp q.1) (mulP Fp Z g) q.2) ↔
      xs.length + outOfDomain ≤ r :=
  trace_masks_T1_gz xs hx z hz Z hZx hZz hZw r
theorem margin_covers : outOfDomain < margin := by decide

/-- G is one polynomial over F_p^3, committed as its three coordinates. -/
theorem gCols_is (x : E3 (Fin p)) : [x.x0, x.x1, x.x2].length = gCols := rfl

end Shield.LemmaU.Consts
