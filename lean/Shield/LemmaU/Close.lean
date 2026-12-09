-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.ZMod
import Shield.LemmaU.Pocklington
import Shield.LemmaU.Cube
import Shield.LemmaU.Masks

/-!
# The field steps at p

`Fp`: F_p as a field (p prime, `p_prime`). `two_no_cube` (item 5): 2 has no
cube root in F_p, for y^3 = 2 would give 2^((p-1)/3) = y^(p-1) = 1 by
Fermat, against `two_not_a_cube`. So `Fp3 = ext3 Fp 2` is the field
F_p[t]/(t^3 - 2) of the verifier, and `masks_onto_T1` is step 6 there.
-/

namespace Shield.LemmaU

open Shield.Prime (zmod p_prime fermat_unit pow_mod_base')
open Shield.Field (p)

/-- F_p. -/
def Fp : Fld (Fin p) := zmod p p_prime

def two : Fin p := ⟨2, by decide⟩

theorem cube_val (y : Fin p) : (cube Fp y).val = y.val ^ 3 % p := by
  show y.val * ((y.val * y.val) % p) % p = _
  rw [Shield.Prime.mul_mod_mod', Nat.pow_succ, Nat.pow_two, Nat.mul_comm]

theorem two_no_cube : ∀ y : Fin p, cube Fp y ≠ two := by
  intro y h
  have hv : y.val ^ 3 % p = 2 := by rw [← cube_val, h]; rfl
  have h0 : y.val ≠ 0 := fun h0 => by rw [h0] at hv; simp at hv
  have hnd : ¬ p ∣ y.val := fun hd =>
    absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd) (by have := y.isLt; omega)
  have hf := fermat_unit p_prime hnd
  apply two_not_a_cube
  rw [← hv, pow_mod_base', ← Nat.pow_mul, show 3 * ((p - 1) / 3) = p - 1 by decide]
  exact hf

/-- F_p[t]/(t^3 - 2), the extension of the verifier. -/
def Fp3 : Fld (E3 (Fin p)) := ext3 Fp two two_no_cube

/-- Step 6 at T1: at any distinct points of F_p^3, any values are taken by a
mask with as many coefficients. -/
theorem masks_onto_T1 (xs : List (E3 (Fin p))) (hx : xs.Pairwise (· ≠ ·)) (vs : List (E3 (Fin p)))
    (hv : vs.length = xs.length) :
    ∃ g : List (E3 (Fin p)), g.length ≤ xs.length ∧
      ∀ q ∈ xs.zip vs, evalP Fp3 q.1 (mulP Fp3 [Fp3.one] g) = q.2 :=
  masks_onto Fp two two_no_cube xs hx vs hv

end Shield.LemmaU
