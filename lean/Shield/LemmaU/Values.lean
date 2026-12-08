-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Statement

/-!
# Lemma U as docs/04 states it

Factors: X - x_i for s distinct points, and monic factors cs (the minimal
polynomials of z and gz, of degree 3 each). The map g -> (values of Z g at
the x_i, Z g modulo each of cs) is onto F^s times the residues exactly
when r >= s + deg cs. With cs of c cubic factors, r >= s + 3c.
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F)

theorem degS_linear : ∀ xs : List F, degS (xs.map fun x => [K.neg x]) = xs.length
  | [] => rfl
  | x :: xs => by
    have := degS_linear xs
    simp only [degS, List.map_cons, List.map_map, List.sum_cons] at this ⊢
    simp only [Function.comp_def, List.length_cons, List.length_nil] at this ⊢
    omega

theorem degS_append : ∀ a b : List (List F), degS (a ++ b) = degS a + degS b
  | [], b => by simp [degS]
  | x :: a, b => by
    have := degS_append a b
    simp only [degS, List.cons_append, List.map_cons, List.sum_cons] at this ⊢
    omega

theorem lemma_u_values (xs : List F) (cs : List (List F)) (hx : xs.Pairwise (· ≠ ·))
    (hcx : ∀ x ∈ xs, ∀ c ∈ cs, evalP K x (monic K c) ≠ K.zero) (hcc : Coprime K cs) (Z : List F)
    (hZx : ∀ x ∈ xs, evalP K x Z ≠ K.zero) (hZc : ∀ c ∈ cs, Unit K (monic K c) Z) (r : Nat) :
    (∀ vs : List F, vs.length = xs.length → ∀ ts : List (List F), ts.length = cs.length →
      ∃ g : List F, g.length ≤ r ∧ (∀ p ∈ xs.zip vs, evalP K p.1 (mulP K Z g) = p.2) ∧
        ∀ p ∈ cs.zip ts, CongM K (monic K p.1) (mulP K Z g) p.2) ↔
      xs.length + degS cs ≤ r := by
  let ms := xs.map (fun x => [K.neg x]) ++ cs
  have hc : Coprime K ms := by
    rw [Coprime, List.pairwise_append, List.pairwise_map]
    refine ⟨hx.imp fun h => unit_linear K h, hcc, fun a ha b hb => ?_⟩
    obtain ⟨x, hxs, rfl⟩ := List.mem_map.1 ha
    exact unit_of_eval K (hcx x hxs b hb)
  have hZ : ∀ m ∈ ms, Unit K (monic K m) Z := fun m hm => by
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨x, hxs, rfl⟩ := List.mem_map.1 hm
      exact unit_of_eval K (hZx x hxs)
    · exact hZc m hm
  have hdeg : degS ms = xs.length + degS cs := by
    rw [degS_append, degS_linear]
  constructor
  · intro h
    rw [← hdeg]
    refine bound_of_onto K hc hZ fun t => ?_
    obtain ⟨g, hg, hv, hr⟩ := h (xs.map fun x => evalP K x t) (by simp) (cs.map fun _ => t) (by simp)
    refine ⟨g, hg, fun m hm => ?_⟩
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨x, hxs, rfl⟩ := List.mem_map.1 hm
      have e := hv _ (mem_zip_map (fun x => evalP K x t) hxs)
      exact cong_trans K ((value_iff K x _ _).2 e) (cong_symm K (cong_eval K x t))
    · exact hr _ (mem_zip_map (fun _ => t) hm)
  · intro hd vs hvs ts hts
    have hl : (vs.map fun v => [v]).length = (xs.map fun x => [K.neg x]).length := by simp [hvs]
    obtain ⟨g, hg, hall⟩ := onto_of_bound K hc hZ (hdeg ▸ hd) ((vs.map fun v => [v]) ++ ts)
      (by simp [ms, hvs, hts])
    have hz : ms.zip ((vs.map fun v => [v]) ++ ts) =
        ((xs.zip vs).map fun p => ([K.neg p.1], [p.2])) ++ cs.zip ts := by
      simp only [ms]
      rw [List.zip_append hl.symm, List.zip_map]
      rfl
    refine ⟨g, hg, fun p hp => ?_, fun p hp => hall p (by rw [hz]; exact List.mem_append_right _ hp)⟩
    have := hall ([K.neg p.1], [p.2]) (by rw [hz]; exact List.mem_append_left _ (List.mem_map_of_mem _ hp))
    exact (value_iff K p.1 p.2 _).1 this

end Shield.LemmaU
