-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.CubicUnit
import Shield.LemmaU.Values
import Shield.LemmaU.Close

/-!
# Step 1 with its hypotheses discharged, and at T1

`trace_masks`: over F with a not a cube, for distinct points xs of F, two
points z and w of K outside F with different cubics, and Z not vanishing
at any of them, the map g -> (Z g at the xs, Z g modulo the cubic of z,
modulo the cubic of w) is onto exactly when the number of coefficients
of g is at least |xs| + 6. Every hypothesis of `lemma_u_values` comes from
the cubic of a point (`mz_no_root`, `coprime_of_ne`, `unit_of_ne`), and a
residue modulo the cubic of z is a value at z (`cong_iff_value`).
`trace_masks_T1` is the same over F_p with t^3 = 2.
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F) (a : F)

theorem trace_masks (hcube : ∀ y : F, cube K y ≠ a) (xs : List F) (hx : xs.Pairwise (· ≠ ·))
    (z w : E3 F) (hz : ¬ (z.x1 = K.zero ∧ z.x2 = K.zero)) (hw : ¬ (w.x1 = K.zero ∧ w.x2 = K.zero))
    (hne : mz K a z ≠ mz K a w) (Z : List F) (hZx : ∀ x ∈ xs, evalP K x Z ≠ K.zero)
    (hZz : evK K a z Z ≠ zero3 K a) (hZw : evK K a w Z ≠ zero3 K a) (r : Nat) :
    (∀ vs : List F, vs.length = xs.length → ∀ ts : List (List F), ts.length = 2 →
      ∃ g : List F, g.length ≤ r ∧ (∀ p ∈ xs.zip vs, evalP K p.1 (mulP K Z g) = p.2) ∧
        ∀ p ∈ [mz K a z, mz K a w].zip ts, CongM K (monic K p.1) (mulP K Z g) p.2) ↔
      xs.length + 6 ≤ r := by
  have hcx : ∀ x ∈ xs, ∀ c ∈ [mz K a z, mz K a w], evalP K x (monic K c) ≠ K.zero := by
    intro x _ c hc
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact mz_no_root K a hcube z hz x
    · exact mz_no_root K a hcube w hw x
  have hcc : Coprime K [mz K a z, mz K a w] :=
    List.Pairwise.cons (fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact coprime_of_ne K a hcube z w hz hne)
      (List.Pairwise.cons (fun _ hb => absurd hb (List.not_mem_nil _)) List.Pairwise.nil)
  have hZc : ∀ c ∈ [mz K a z, mz K a w], Unit K (monic K c) Z := by
    intro c hc
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact unit_of_ne K a hcube z hz Z hZz
    · exact unit_of_ne K a hcube w hw Z hZw
  have h := lemma_u_values K xs [mz K a z, mz K a w] hx hcx hcc Z hZx hZc r
  have hdeg : degS [mz K a z, mz K a w] = 6 := rfl
  rw [hdeg] at h
  exact h

/-- Step 1 at T1: F_p, t^3 = 2. -/
theorem trace_masks_T1 (xs : List (Fin Shield.Field.p)) (hx : xs.Pairwise (· ≠ ·))
    (z w : E3 (Fin Shield.Field.p)) (hz : ¬ (z.x1 = Fp.zero ∧ z.x2 = Fp.zero))
    (hw : ¬ (w.x1 = Fp.zero ∧ w.x2 = Fp.zero)) (hne : mz Fp two z ≠ mz Fp two w)
    (Z : List (Fin Shield.Field.p)) (hZx : ∀ x ∈ xs, evalP Fp x Z ≠ Fp.zero)
    (hZz : evK Fp two z Z ≠ zero3 Fp two) (hZw : evK Fp two w Z ≠ zero3 Fp two) (r : Nat) :
    (∀ vs : List (Fin Shield.Field.p), vs.length = xs.length →
      ∀ ts : List (List (Fin Shield.Field.p)), ts.length = 2 →
      ∃ g : List (Fin Shield.Field.p), g.length ≤ r ∧ (∀ p ∈ xs.zip vs, evalP Fp p.1 (mulP Fp Z g) = p.2) ∧
        ∀ p ∈ [mz Fp two z, mz Fp two w].zip ts, CongM Fp (monic Fp p.1) (mulP Fp Z g) p.2) ↔
      xs.length + 6 ≤ r :=
  trace_masks Fp two two_no_cube xs hx z w hz hw hne Z hZx hZz hZw r

end Shield.LemmaU
