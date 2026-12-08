-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Product
import Shield.LemmaU.Onto

/-!
# Lemma U

docs/04 section 4.1. For pairwise coprime monic factors of total degree D
and a Z that is a unit modulo each, g -> (Z g mod each factor) from the
polynomials of length at most r is onto exactly when r >= D (`lemma_u`).
`lemma_u_values` is the form docs/04 states: s distinct points x_i, where
the residue is the value P(x_i), and the minimal polynomials of z and gz.

Hypotheses left to the caller, on paper in docs/04: each minimal
polynomial has no root in F_p, two distinct minimal polynomials are
coprime, and Z_(H\R) is a unit modulo each (F_p[X]/(m_z) is a field and
z is no root of Z_(H\R)). Z_(H\R) has no root among the x_i (L is
disjoint from H).
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F)

theorem mem_zip_map {α β : Type} (f : α → β) : ∀ {ms : List α} {m : α}, m ∈ ms →
    (m, f m) ∈ ms.zip (ms.map f)
  | _ :: _, _, .head _ => by simp
  | _ :: _, _, .tail _ h => by
    simp only [List.map_cons, List.zip_cons_cons]
    exact List.mem_cons_of_mem _ (mem_zip_map f h)

theorem unit_mod_prod {ms : List (List F)} {Z : List F} (hc : Coprime K ms)
    (hZ : ∀ m ∈ ms, Unit K (monic K m) Z) {m : List F} (he : Eqv K (prodM K ms) (monic K m)) :
    ∃ W, CongM K (monic K m) (mulP K Z W) [K.one] :=
  let ⟨W, hW⟩ := unit_prod K Z ms hc hZ
  ⟨W, cong_trans K (cong_of_eqv K (mulP_comm K _ _)) (cong_congr_mod K he hW)⟩

theorem onto_of_bound {ms : List (List F)} (hc : Coprime K ms) {Z : List F}
    (hZ : ∀ m ∈ ms, Unit K (monic K m) Z) {r : Nat} (hd : degS ms ≤ r) (ts : List (List F))
    (hl : ts.length = ms.length) :
    ∃ g : List F, g.length ≤ r ∧ ∀ p ∈ ms.zip ts, CongM K (monic K p.1) (mulP K Z g) p.2 := by
  obtain ⟨m, hm, he⟩ := prod_monic K ms
  obtain ⟨W, hW⟩ := unit_mod_prod K hc hZ he
  obtain ⟨t, ht⟩ := crt_list K ms ts hc hl
  obtain ⟨g, hg, hcg⟩ := (onto_iff K m Z W hW r).2 (hm ▸ hd) t
  exact ⟨g, hg, fun p hp => cong_trans K
    (div_of_prod K (List.of_mem_zip hp).1 (cong_congr_mod K (eqv_symm K he) hcg)) (ht p hp)⟩

theorem bound_of_onto {ms : List (List F)} (hc : Coprime K ms) {Z : List F}
    (hZ : ∀ m ∈ ms, Unit K (monic K m) Z) {r : Nat}
    (h : ∀ t : List F, ∃ g : List F, g.length ≤ r ∧ ∀ m ∈ ms, CongM K (monic K m) (mulP K Z g) t) :
    degS ms ≤ r := by
  obtain ⟨m, hm, he⟩ := prod_monic K ms
  obtain ⟨W, hW⟩ := unit_mod_prod K hc hZ he
  rw [← hm]
  refine (onto_iff K m Z W hW r).1 fun t => ?_
  obtain ⟨g, hg, hall⟩ := h t
  exact ⟨g, hg, cong_congr_mod K he (div_prod K _ ms hc hall)⟩

/-- Lemma U for pairwise coprime monic factors. -/
theorem lemma_u (ms : List (List F)) (hc : Coprime K ms) (Z : List F)
    (hZ : ∀ m ∈ ms, Unit K (monic K m) Z) (r : Nat) :
    (∀ ts : List (List F), ts.length = ms.length →
      ∃ g : List F, g.length ≤ r ∧ ∀ p ∈ ms.zip ts, CongM K (monic K p.1) (mulP K Z g) p.2) ↔
      degS ms ≤ r :=
  ⟨fun h => bound_of_onto K hc hZ fun t =>
    let ⟨g, hg, hall⟩ := h (ms.map fun _ => t) (by simp)
    ⟨g, hg, fun _ hm => hall _ (mem_zip_map (fun _ => t) hm)⟩,
   fun hd => onto_of_bound K hc hZ hd⟩

end Shield.LemmaU
