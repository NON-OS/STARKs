-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.Eval

/-!
# A product of pairwise coprime monic factors

`prodM K ms` is the product of the monic factors X^(d_i) + m_i. It is
monic of degree the sum of the d_i; a polynomial divisible by each factor
is divisible by the product; every list of residues, one a factor, has a
common lift; a unit modulo each factor is a unit modulo the product.
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F)

def prodM : List (List F) → List F
  | [] => [K.one]
  | m :: ms => mulP K (monic K m) (prodM ms)

/-- The degree of the product. -/
def degS (ms : List (List F)) : Nat := (ms.map List.length).sum

/-- Pairwise coprime factors. -/
def Coprime (ms : List (List F)) : Prop := ms.Pairwise fun a b => Unit K (monic K a) (monic K b)

theorem prod_monic : ∀ ms : List (List F), ∃ m, m.length = degS ms ∧ Eqv K (prodM K ms) (monic K m)
  | [] => ⟨[], rfl, eqv_refl K _⟩
  | a :: ms => by
    obtain ⟨m, hl, he⟩ := prod_monic ms
    refine ⟨low K (mulP K (monic K a) (monic K m)) (a.length + m.length), ?_, ?_⟩
    · simp [length_low, degS, hl]
    · exact eqv_trans K (mulP_congr_right K _ he) (monic_mul K a m)

theorem div_one (f : List F) : Div K [K.one] f :=
  ⟨f, eqv_symm K (eqv_trans K (mulP_comm K f _) (mulP_one_left K f))⟩

theorem unit_head (m : List F) : ∀ ms : List (List F), (∀ b ∈ ms, Unit K (monic K m) (monic K b)) →
    Unit K (monic K m) (prodM K ms)
  | [], _ => ⟨[K.one], cong_of_eqv K (mulP_one_left K _)⟩
  | b :: ms, h => unit_mul K (h b (List.mem_cons_self _ _))
      (unit_head m ms fun b' hb => h b' (List.mem_cons_of_mem _ hb))

theorem unit_prod (Z : List F) : ∀ ms : List (List F), Coprime K ms →
    (∀ m ∈ ms, Unit K (monic K m) Z) → Unit K (prodM K ms) Z
  | [], _, _ => ⟨[K.one], div_one K _⟩
  | m :: ms, hc, hZ => by
    rw [Coprime, List.pairwise_cons] at hc
    exact unit_of_both K (unit_head K m ms hc.1) (hZ m (List.mem_cons_self _ _))
      (unit_prod Z ms hc.2 fun m' h => hZ m' (List.mem_cons_of_mem _ h))

theorem div_prod (f : List F) : ∀ ms : List (List F), Coprime K ms →
    (∀ m ∈ ms, Div K (monic K m) f) → Div K (prodM K ms) f
  | [], _, _ => div_one K f
  | m :: ms, hc, hd => by
    rw [Coprime, List.pairwise_cons] at hc
    exact div_both K (unit_head K m ms hc.1) (hd m (List.mem_cons_self _ _))
      (div_prod f ms hc.2 fun m' h => hd m' (List.mem_cons_of_mem _ h))

theorem div_of_prod {f : List F} : ∀ {ms : List (List F)} {m : List F}, m ∈ ms →
    Div K (prodM K ms) f → Div K (monic K m) f
  | _ :: _, _, .head _, h => div_left_factor K h
  | _ :: _, _, .tail _ hm, h => div_of_prod hm (div_right_factor K h)

theorem crt_list : ∀ (ms ts : List (List F)), Coprime K ms → ts.length = ms.length →
    ∃ t, ∀ p ∈ ms.zip ts, CongM K (monic K p.1) t p.2
  | [], _, _, _ => ⟨[], fun _ hp => absurd hp (List.not_mem_nil _)⟩
  | _ :: _, [], _, h => Nat.noConfusion h
  | m :: ms, t1 :: ts, hc, hl => by
    rw [Coprime, List.pairwise_cons] at hc
    obtain ⟨t', ht'⟩ := crt_list ms ts hc.2 (Nat.succ.inj hl)
    obtain ⟨t, h1, h2⟩ := crt K (unit_head K m ms hc.1) t1 t'
    refine ⟨t, fun p hp => ?_⟩
    rw [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with e | hp
    · subst e; exact h1
    · exact cong_trans K (div_of_prod K (List.of_mem_zip hp).1 h2) (ht' p hp)

end Shield.LemmaU
