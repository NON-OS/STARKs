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

Hypotheses of `lemma_u_values`, and what ensures each in the protocol:
- `hcx`, no point is a root of a minimal polynomial, and `hcc`, distinct
  minimal polynomials are coprime: K = F_p[X]/(X^3 - 2) (docs/01 line 12,
  `stark8/src/fp3.rs`), and X^3 - 2 is irreducible since 2 is not a cube
  (`stark8/tests/field.rs`, `two_is_not_a_cube_so_x3_minus_2_is_irreducible`,
  `cubic_extension_is_a_field`). So a z outside F_p has an irreducible cubic
  minimal polynomial, with no root in F_p, and two distinct ones are coprime;
  a z in F_p is a point instead. That field theory step is on paper.
- `hZc`, Z_(H\R) is a unit modulo the minimal polynomials of z and gz:
  the roots of Z_(H\R) lie in H, and `draw_z` (`stark8/src/stark/mod.rs`)
  redraws until z^n != 1 and (z/s)^|L| != 1; gz follows, as g^n = 1
  (`stark8/src/stark/draw_z_tests.rs`). In K, a field, Z(z) != 0 makes Z
  invertible modulo m_z: on paper, as above.
- `hZx`, Z_(H\R) has no root among the points of L: L = s<w_L> with s
  outside every power of two subgroup, so L never meets H
  (`stark8/tests/lemma_u.rs`, `the_shift_is_outside_every_power_of_two_subgroup`).
The bound itself is tied to the code: `stark8/tests/lemma_u.rs` computes
s + 3c = 2q + 6 from T1 and asserts that `zk::rows` at T1 is at least it.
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
