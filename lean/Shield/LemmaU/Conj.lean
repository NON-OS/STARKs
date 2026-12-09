-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.TraceT1

/-!
# z and gz never share a cubic

The constant term of the cubic of z is -N(z), and N(c z) = c^3 N(z) for c
in F (`norm_scale`). So if z and c z had one cubic, N(z) = c^3 N(z) with
N(z) ≠ 0, and c^3 = 1. The generator g of the trace domain of T1 is
7^((p-1)/2^11), of order 2^11, with g^3 ≠ 1 (`g_cube_ne_one`, decided), so
z and gz always have different cubics: the hypothesis `hne` of
`trace_masks_T1` holds for every z outside F_p, and Frobenius conjugates
of z are never g z (`trace_masks_T1_gz`).
-/

namespace Shield.LemmaU

open T CubMirror

variable {F : Type} (K : Fld F) (a : F)

def scale (c : F) (z : E3 F) : E3 F := ⟨K.mul c z.x0, K.mul c z.x1, K.mul c z.x2⟩

def Cv : Ex := .v 4

theorem normScaleCheck :
    check (normE ⟨.mul Cv zt.a, .mul Cv zt.b, .mul Cv zt.c⟩) (.mul (cE Cv) (normE zt)) = true := by decide

theorem norm_scale (c : F) (z : E3 F) : norm3 K a (scale K c z) = K.mul (cube K c) (norm3 K a z) :=
  check_sound K (envZ K a z c) _ _ normScaleCheck

theorem mz_ne_scale (hcube : ∀ y : F, cube K y ≠ a) (z : E3 F) (hz0 : z ≠ ⟨K.zero, K.zero, K.zero⟩)
    (s : F) (hc : cube K s ≠ K.one) : mz K a z ≠ mz K a (scale K s z) := by
  intro h
  have h0 := congrArg (fun l => c K l 0) h
  simp only [mz, c_cons_zero] at h0
  have hn : norm3 K a z = norm3 K a (scale K s z) := by
    rw [← Fld.neg_neg K (norm3 K a z), h0, Fld.neg_neg]
  rw [norm_scale] at hn
  have hN : norm3 K a z ≠ K.zero := by
    cases z with
    | mk x0 x1 x2 => exact norm_ne_zero K a hcube x0 x1 x2 hz0
  apply hc
  -- N = c^3 N with N ≠ 0 gives c^3 = 1
  have e : K.mul (cube K s) (norm3 K a z) = K.mul K.one (norm3 K a z) := by rw [← hn, Fld.one_mul]
  have := congrArg (fun y => K.mul y (K.inv (norm3 K a z))) e
  simp only [K.mul_assoc, K.mul_inv _ hN, K.mul_one] at this
  exact this

/-- The generator of the trace domain at T1: 7^((p-1)/2^11). -/
def gT : Fin Shield.Field.p := ⟨455906449640507599, by decide⟩

set_option maxRecDepth 100000 in
theorem gT_is_root : 7 ^ ((Shield.Field.p - 1) / 2 ^ 11) % Shield.Field.p = gT.val := by
  rw [← Shield.Field.powMod_eq 64 7 _ _ (by decide)]
  decide

theorem g_cube_ne_one : cube Fp gT ≠ Fp.one := by
  intro h
  have := congrArg Fin.val h
  rw [cube_val] at this
  exact absurd this (by decide)

theorem gT_ne_zero : gT ≠ Fp.zero := by decide

/-- Step 1 at T1 for the pair the prover uses, z and g z: the different
cubics are a theorem, not a hypothesis. -/
theorem trace_masks_T1_gz (xs : List (Fin Shield.Field.p)) (hx : xs.Pairwise (· ≠ ·))
    (z : E3 (Fin Shield.Field.p)) (hz : ¬ (z.x1 = Fp.zero ∧ z.x2 = Fp.zero))
    (Z : List (Fin Shield.Field.p)) (hZx : ∀ x ∈ xs, evalP Fp x Z ≠ Fp.zero)
    (hZz : evK Fp two z Z ≠ zero3 Fp two) (hZw : evK Fp two (scale Fp gT z) Z ≠ zero3 Fp two) (r : Nat) :
    (∀ vs : List (Fin Shield.Field.p), vs.length = xs.length →
      ∀ ts : List (List (Fin Shield.Field.p)), ts.length = 2 →
      ∃ g : List (Fin Shield.Field.p), g.length ≤ r ∧ (∀ p ∈ xs.zip vs, evalP Fp p.1 (mulP Fp Z g) = p.2) ∧
        ∀ p ∈ [mz Fp two z, mz Fp two (scale Fp gT z)].zip ts, CongM Fp (monic Fp p.1) (mulP Fp Z g) p.2) ↔
      xs.length + 6 ≤ r := by
  have hz0 : z ≠ ⟨Fp.zero, Fp.zero, Fp.zero⟩ := fun h => hz (by rw [h]; exact ⟨rfl, rfl⟩)
  have hw : ¬ ((scale Fp gT z).x1 = Fp.zero ∧ (scale Fp gT z).x2 = Fp.zero) := by
    intro ⟨h1, h2⟩
    apply hz
    have gi := Fp.mul_inv gT gT_ne_zero
    constructor
    · rw [← Fp.one_mul z.x1, ← gi, Fp.mul_comm gT, Fp.mul_assoc, show Fp.mul gT z.x1 = Fp.zero from h1,
        Fld.mul_zero]
    · rw [← Fp.one_mul z.x2, ← gi, Fp.mul_comm gT, Fp.mul_assoc, show Fp.mul gT z.x2 = Fp.zero from h2,
        Fld.mul_zero]
  exact trace_masks_T1 xs hx z (scale Fp gT z) hz hw
    (mz_ne_scale Fp two two_no_cube z hz0 gT g_cube_ne_one) Z hZx hZz hZw r

/-- z in F_p (about one draw in p^2): z and g z are two more points of F_p,
and the bound is s + 2, inside the margin. -/
theorem trace_masks_T1_base (xs : List (Fin Shield.Field.p)) (hx : xs.Pairwise (· ≠ ·))
    (Z : List (Fin Shield.Field.p)) (hZx : ∀ x ∈ xs, evalP Fp x Z ≠ Fp.zero) (r : Nat) :
    (∀ vs : List (Fin Shield.Field.p), vs.length = xs.length →
      ∃ g : List (Fin Shield.Field.p), g.length ≤ r ∧ ∀ p ∈ xs.zip vs, evalP Fp p.1 (mulP Fp Z g) = p.2) ↔
      xs.length ≤ r := by
  have h := lemma_u_values Fp xs [] hx (fun _ _ _ hc => absurd hc (List.not_mem_nil _)) List.Pairwise.nil Z hZx
    (fun _ hc => absurd hc (List.not_mem_nil _)) r
  have hd : degS (F := Fin Shield.Field.p) [] = 0 := rfl
  rw [hd, Nat.add_zero] at h
  rw [← h]
  constructor
  · intro H vs hv ts hts
    obtain ⟨g, hg, hval⟩ := H vs hv
    refine ⟨g, hg, hval, fun p hp => ?_⟩
    simp at hp
  · intro H vs hv
    obtain ⟨g, hg, hval, _⟩ := H vs hv [] rfl
    exact ⟨g, hg, hval⟩

end Shield.LemmaU
