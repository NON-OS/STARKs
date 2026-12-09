-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Ext3Inv
import Shield.LemmaU.Values

/-!
# Step 6: the composition masks

Each composition mask ρ_j has q + 1 coefficients in K = F[t]/(t^3 - a) and
a proof reveals the chunk at q + 1 distinct points of K (the q queries,
which lie in F, and z). `masks_onto`: for any distinct points of K, every
list of values at them is taken by a polynomial with as many coefficients
as there are points. It is `lemma_u_values` over the field `ext3`, with no
cubic factor and Z = 1; the field needs only that a is not a cube in F.
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F) (a : F)

theorem evalP_one {G : Type} (L : Fld G) (x : G) : evalP L x [L.one] = L.one := by
  simp only [evalP, Fld.mul_zero, L.add_zero]

/-- Distinct points of K, any values at them: a polynomial with as many
coefficients as points takes them (times Z = 1). -/
theorem masks_onto (hcube : ∀ y : F, cube K y ≠ a) (xs : List (E3 F)) (hx : xs.Pairwise (· ≠ ·))
    (vs : List (E3 F)) (hv : vs.length = xs.length) :
    ∃ g : List (E3 F), g.length ≤ xs.length ∧
      ∀ p ∈ xs.zip vs, evalP (ext3 K a hcube) p.1 (mulP (ext3 K a hcube) [(ext3 K a hcube).one] g) = p.2 := by
  let L := ext3 K a hcube
  have h := (lemma_u_values L xs [] hx (fun _ _ _ hc => absurd hc (List.not_mem_nil _)) List.Pairwise.nil
    [L.one] (fun x _ => by rw [evalP_one]; exact fun h => L.zero_ne_one h.symm)
    (fun _ hc => absurd hc (List.not_mem_nil _)) xs.length).2 (by simp [degS])
  obtain ⟨g, hg, hval, _⟩ := h vs hv [] rfl
  exact ⟨g, hg, hval⟩

end Shield.LemmaU
