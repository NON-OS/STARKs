-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.LemmaU.E3Check
import Shield.LemmaU.Eval

/-!
# The cubic of z

For z in K, `mz z` is the low part of X^3 - T X^2 + S X - N, with T = 3 z0,
S = 3 z0^2 - 3a z1 z2 and N the norm of z: the characteristic polynomial of
multiplication by z. `mz_root`: it vanishes at z. `mz_eval`: at x in F it
is N(x - z), so for z outside F and a not a cube it has no root in F
(`mz_no_root`).
-/

namespace Shield.LemmaU

variable {F : Type} (K : Fld F) (a : F)

def trc (z : E3 F) : F := K.add z.x0 (K.add z.x0 z.x0)

def snd (z : E3 F) : F :=
  let q := K.mul a (K.mul z.x1 z.x2)
  let w := K.mul z.x0 z.x0
  sub K (K.add w (K.add w w)) (K.add q (K.add q q))

def mz (z : E3 F) : List F := [K.neg (norm3 K a z), snd K a z, K.neg (trc K z)]

namespace CubMirror

open T

def A : Ex := .v 3
def X : Ex := .v 4
def sE (x y : Ex) : Ex := .add x (.neg y)
def cE (y : Ex) : Ex := .mul y (.mul y y)

def normE (u : T) : Ex :=
  let t := Ex.mul A (.mul u.a (.mul u.b u.c))
  sE (.add (cE u.a) (.add (.mul A (cE u.b)) (.mul (.mul A A) (cE u.c)))) (.add t (.add t t))

def zt : T := ⟨.v 0, .v 1, .v 2⟩
def trE : Ex := .add zt.a (.add zt.a zt.a)
def sndE : Ex :=
  let q := Ex.mul A (.mul zt.b zt.c)
  let w := Ex.mul zt.a zt.a
  sE (.add w (.add w w)) (.add q (.add q q))

def monE : List Ex := [.neg (normE zt), sndE, .neg trE, .o]

def hornE (x : Ex) : List Ex → Ex
  | [] => .z
  | c :: p => .add c (.mul x (hornE x p))

theorem root : checkT (evT A zt monE) zT = true := by decide

theorem atx : check (hornE X monE) (normE ⟨sE X zt.a, .neg zt.b, .neg zt.c⟩) = true := by decide

end CubMirror

open CubMirror T

def envZ (z : E3 F) (x : F) : Nat → F := fun n => [z.x0, z.x1, z.x2, a, x].getD n K.zero

theorem mz_root (z : E3 F) : evK K a z (monic K (mz K a z)) = zero3 K a := by
  have h := checkT_sound K (envZ K a z K.zero) _ _ root
  rw [denT_evT K a (envZ K a z K.zero) A rfl zt monE] at h
  exact h.trans (zero3_eq K a).symm

theorem mz_eval (z : E3 F) (x : F) :
    evalP K x (monic K (mz K a z)) = norm3 K a ⟨sub K x z.x0, K.neg z.x1, K.neg z.x2⟩ :=
  check_sound K (envZ K a z x) _ _ atx

theorem mz_no_root (hcube : ∀ y : F, cube K y ≠ a) (z : E3 F) (hz : ¬ (z.x1 = K.zero ∧ z.x2 = K.zero))
    (x : F) : evalP K x (monic K (mz K a z)) ≠ K.zero := by
  rw [mz_eval]
  apply norm_ne_zero K a hcube
  intro h
  have h1 := congrArg E3.x1 h
  have h2 := congrArg E3.x2 h
  simp only at h1 h2
  exact hz ⟨by rw [← Fld.neg_neg K z.x1, h1, Fld.neg_zero], by rw [← Fld.neg_neg K z.x2, h2, Fld.neg_zero]⟩

end Shield.LemmaU
