-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.EvalK

/-!
# Identities in the cubic extension, by reflection

`T` is a triple of expressions; `addT`, `mulT`, `embT` and `evT` mirror
add3, mul3 (its coordinate form `mulF`), the embedding of F and `evK`.
`denT_evT`: the triple an `evT` term denotes is the `evK` of the
polynomial it mirrors. `checkT_sound`: three coordinate checks give an
equality of triples. So an identity between values in K is one decision.
-/

namespace Shield.LemmaU

structure T where
  a : Ex
  b : Ex
  c : Ex

namespace T

def zT : T := ⟨.z, .z, .z⟩
def embT (c : Ex) : T := ⟨c, .z, .z⟩
def addT (u v : T) : T := ⟨.add u.a v.a, .add u.b v.b, .add u.c v.c⟩
def mulT (A : Ex) (u v : T) : T :=
  ⟨.add (.mul u.a v.a) (.mul A (.add (.mul u.b v.c) (.mul u.c v.b))),
   .add (.add (.mul u.a v.b) (.mul u.b v.a)) (.mul A (.mul u.c v.c)),
   .add (.add (.mul u.a v.c) (.mul u.b v.b)) (.mul u.c v.a)⟩
def evT (A : Ex) (zt : T) : List Ex → T
  | [] => zT
  | c :: p => addT (embT c) (mulT A zt (evT A zt p))

def checkT (u v : T) : Bool := check u.a v.a && check u.b v.b && check u.c v.c

end T

open T

variable {F : Type} (K : Fld F) (a : F) (env : Nat → F)

def denT (t : T) : E3 F := ⟨den K env t.a, den K env t.b, den K env t.c⟩

theorem denT_add (u v : T) : denT K env (addT u v) = add3 K a (denT K env u) (denT K env v) := by
  rw [add3_eq]; rfl

theorem denT_mul (A : Ex) (hA : den K env A = a) (u v : T) :
    denT K env (mulT A u v) = mul3 K a (denT K env u) (denT K env v) := by
  rw [mul3_eq]; subst hA; rfl

theorem denT_evT (A : Ex) (hA : den K env A = a) (zt : T) :
    ∀ cs : List Ex, denT K env (evT A zt cs) = evK K a (denT K env zt) (cs.map (den K env))
  | [] => (zero3_eq K a).symm
  | c :: p => by
    rw [evT, denT_add K a, denT_mul K a env A hA, denT_evT A hA zt p]
    rfl

theorem checkT_sound (u v : T) (h : checkT u v = true) : denT K env u = denT K env v := by
  simp only [checkT, Bool.and_eq_true] at h
  obtain ⟨⟨ha, hb⟩, hc⟩ := h
  simp only [denT, check_sound K env _ _ ha, check_sound K env _ _ hb, check_sound K env _ _ hc]

end Shield.LemmaU
