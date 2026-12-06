-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.Hash
import Shield.Key

/-! The first declarations of `Shield.Nullifier`, which imports this file: `has` to `a_batch_step`. -/

namespace Shield.Nullifier

open Shield.Hash
variable {D : Type} [DecidableEq D]

def has (x : D) : List D → Bool
  | [] => false
  | y :: ys => if y = x then true else has x ys

/-- the contract's insert: a repeat is refused, a fresh value is prepended -/
protected def insert (nf : D) (s : List D) : Option (List D) :=
  if has nf s then none else some (nf :: s)

/-- a batch of inserts, refused as a whole if any one is -/
def insertAll : List D → List D → Option (List D)
  | [], s => some s
  | nf :: rest, s => Option.bind (Nullifier.insert nf s) (fun s' => insertAll rest s')

/-! membership -/

theorem has_nil (x : D) : has x [] = false := rfl

theorem has_cons_self {x : D} {s : List D} : has x (x :: s) = true := by
  show (if x = x then true else has x s) = true
  exact if_pos (Eq.refl x)

theorem has_cons_of_ne {x y : D} {s : List D} (hne : y ≠ x) : has x (y :: s) = has x s := by
  show (if y = x then true else has x s) = has x s
  exact if_neg hne

/-- insertion never removes anything -/
theorem a_present_value_stays_present {x nf : D} {s : List D} (hx : has x s = true) :
    has x (nf :: s) = true := by
  by_cases e : nf = x
  · show (if nf = x then true else has x s) = true
    exact if_pos e
  · exact (has_cons_of_ne e).trans hx

theorem a_present_value_survives_any_prefix {x : D} {s : List D} (hx : has x s = true) :
    ∀ t : List D, has x (t ++ s) = true := by
  intro t
  induction t with
  | nil => exact hx
  | cons y ys ih =>
    show has x (y :: (ys ++ s)) = true
    exact a_present_value_stays_present ih

theorem a_value_in_the_prefix_is_present {x : D} (s : List D) :
    ∀ t : List D, has x t = true → has x (t ++ s) = true := by
  intro t
  induction t with
  | nil =>
    intro hx
    exact absurd ((has_nil x).symm.trans hx) (by decide)
  | cons y ys ih =>
    intro hx
    by_cases e : y = x
    · show (if y = x then true else has x (ys ++ s)) = true
      exact if_pos e
    · have hys : has x ys = true := (has_cons_of_ne e).symm.trans hx
      exact (has_cons_of_ne e).trans (ih hys)

/-! a single insert -/

theorem an_absent_value_is_accepted {nf : D} {s : List D} (hh : ¬has nf s = true) :
    Nullifier.insert nf s = some (nf :: s) := by
  show (if has nf s = true then none else some (nf :: s)) = some (nf :: s)
  exact if_neg hh

theorem a_fresh_nullifier_is_accepted {nf : D} {s : List D} (h : has nf s = false) :
    Nullifier.insert nf s = some (nf :: s) :=
  an_absent_value_is_accepted (fun e => absurd (h.symm.trans e) (by decide))

theorem a_present_nullifier_is_refused {nf : D} {s : List D} (hh : has nf s = true) :
    Nullifier.insert nf s = none := by
  show (if has nf s = true then none else some (nf :: s)) = none
  exact if_pos hh

theorem an_accepted_insert_prepends {nf : D} {s s' : List D}
    (hi : Nullifier.insert nf s = some s') : s' = nf :: s := by
  by_cases hh : has nf s = true
  · exact Option.noConfusion ((a_present_nullifier_is_refused hh).symm.trans hi)
  · exact (Option.some.inj ((an_absent_value_is_accepted hh).symm.trans hi)).symm

theorem an_accepted_nullifier_is_present {nf : D} {s s' : List D}
    (hi : Nullifier.insert nf s = some s') : has nf s' = true := by
  have e := an_accepted_insert_prepends hi
  subst e
  exact has_cons_self

/-- a second insertion of one value after a successful first is refused -/
theorem a_second_insert_is_refused {nf : D} {s s' : List D}
    (hi : Nullifier.insert nf s = some s') : Nullifier.insert nf s' = none :=
  a_present_nullifier_is_refused (an_accepted_nullifier_is_present hi)

theorem an_accepted_insert_keeps_the_set {x nf : D} {s s' : List D}
    (hi : Nullifier.insert nf s = some s') (hx : has x s = true) : has x s' = true := by
  have e := an_accepted_insert_prepends hi
  subst e
  exact a_present_value_stays_present hx

/-- the set only grows, by one on success -/
theorem an_accepted_insert_grows_by_one {nf : D} {s s' : List D}
    (hi : Nullifier.insert nf s = some s') : s'.length = s.length + 1 := by
  have e := an_accepted_insert_prepends hi
  subst e
  rfl

theorem a_refusal_means_present {nf : D} {s : List D} (hn : Nullifier.insert nf s = none) :
    has nf s = true := by
  by_cases hh : has nf s = true
  · exact hh
  · exact Option.noConfusion ((an_absent_value_is_accepted hh).symm.trans hn)

/-! batches -/

theorem a_batch_step {nf : D} {rest s s' : List D} (hs : insertAll (nf :: rest) s = some s') :
    has nf s = false ∧ insertAll rest (nf :: s) = some s' := by
  by_cases hh : has nf s = true
  · have hn : insertAll (nf :: rest) s = none :=
      (congrArg (fun o => Option.bind o (fun s' => insertAll rest s'))
        (a_present_nullifier_is_refused hh)).trans rfl
    exact Option.noConfusion (hn.symm.trans hs)
  · refine ⟨?_, ?_⟩
    · cases hb : has nf s
      · rfl
      · exact absurd hb hh
    · exact (congrArg (fun o => Option.bind o (fun s' => insertAll rest s'))
        (an_absent_value_is_accepted hh)).symm.trans hs

end Shield.Nullifier
