-- NONOS Operating System (AGPL-3.0-or-later)
import Shield.Hash
import Shield.Key
import Shield.Nullifier.Membership

/-!
The chain's nullifier set. Every accepted spend publishes its nullifiers, the
contract inserts them, and a value already present is refused. With the
nullifier derivation from `Shield.Key`, a second spend of one note collides in
the set, and two distinct notes never do.
-/

namespace Shield.Nullifier

open Shield.Hash

variable {D : Type} [DecidableEq D]

theorem a_batch_grows_by_its_length :
    ∀ (ns s s' : List D), insertAll ns s = some s' → s'.length = s.length + ns.length
  | [], s, s', hs => by
    have e : s = s' := Option.some.inj hs
    subst e
    rfl
  | nf :: rest, s, s', hs => by
    have ih := a_batch_grows_by_its_length rest (nf :: s) s' (a_batch_step hs).2
    have e1 : (nf :: s).length = s.length + 1 := rfl
    have e2 : (nf :: rest).length = rest.length + 1 := rfl
    omega

theorem a_batch_keeps_the_set (x : D) :
    ∀ (ns s s' : List D), has x s = true → insertAll ns s = some s' → has x s' = true
  | [], s, s', hx, hs => by
    have e : s = s' := Option.some.inj hs
    subst e
    exact hx
  | nf :: rest, s, s', hx, hs =>
    a_batch_keeps_the_set x rest (nf :: s) s' (a_present_value_stays_present hx)
      (a_batch_step hs).2

/-- a nullifier spent before a batch stays spent after it -/
theorem a_batch_cannot_replay_an_old_spend {nf : D} {ns s s' : List D} (hx : has nf s = true)
    (hs : insertAll ns s = some s') : Nullifier.insert nf s' = none :=
  a_present_nullifier_is_refused (a_batch_keeps_the_set nf ns s s' hx hs)

/-! the set under the key hierarchy -/

omit [DecidableEq D] in
/-- equal nullifiers under one key came from one note at one position -/
theorem equal_nullifiers_share_note_and_position (h : Compress D) {nk cm cm' t t' : D}
    (e : Key.nullifier h nk cm t = Key.nullifier h nk cm' t') : cm = cm' ∧ t = t' :=
  ⟨(h.inj _ _ _ _ (h.inj _ _ _ _ e).1).2, (h.inj _ _ _ _ e).2⟩

omit [DecidableEq D] in
theorem one_note_retires_under_one_nullifier (h : Compress D) {nk cm cm' t t' : D}
    (hc : cm = cm') (ht : t = t') : Key.nullifier h nk cm t = Key.nullifier h nk cm' t' := by
  subst hc
  subst ht
  rfl

omit [DecidableEq D] in
/-- two notes under one key never collide, whatever their positions -/
theorem distinct_notes_never_collide (h : Compress D) {nk cm cm' t t' : D} (hne : cm ≠ cm') :
    Key.nullifier h nk cm t ≠ Key.nullifier h nk cm' t' :=
  fun e => hne (equal_nullifiers_share_note_and_position h e).1

omit [DecidableEq D] in
theorem distinct_notes_at_one_position (h : Compress D) {nk cm cm' t : D} (hne : cm ≠ cm') :
    Key.nullifier h nk cm t ≠ Key.nullifier h nk cm' t :=
  Key.distinct_notes_retire_apart h hne

/-- a second spend of one note is refused once the first is in the set -/
theorem a_respend_is_refused (h : Compress D) {nk cm t : D} {s s' : List D}
    (hi : Nullifier.insert (Key.nullifier h nk cm t) s = some s') :
    Nullifier.insert (Key.nullifier h nk cm t) s' = none :=
  a_second_insert_is_refused hi

/-- the respend is refused even with other spends accepted in between -/
theorem a_respend_after_a_batch_is_refused (h : Compress D) {nk cm t : D} {s s' s'' ns : List D}
    (hi : Nullifier.insert (Key.nullifier h nk cm t) s = some s')
    (hb : insertAll ns s' = some s'') :
    Nullifier.insert (Key.nullifier h nk cm t) s'' = none :=
  a_batch_cannot_replay_an_old_spend (an_accepted_nullifier_is_present hi) hb

/-- an honest spender of two distinct notes is never refused by their own earlier spend -/
theorem an_honest_second_spend_is_accepted (h : Compress D) {nk cm cm' t t' : D}
    {s s' : List D} (hne : cm ≠ cm')
    (h1 : Nullifier.insert (Key.nullifier h nk cm t) s = some s')
    (hf : has (Key.nullifier h nk cm' t') s = false) :
    Nullifier.insert (Key.nullifier h nk cm' t') s' = some (Key.nullifier h nk cm' t' :: s') := by
  have e := an_accepted_insert_prepends h1
  subst e
  have hd : Key.nullifier h nk cm t ≠ Key.nullifier h nk cm' t' :=
    distinct_notes_never_collide h hne
  have hf' : has (Key.nullifier h nk cm' t') (Key.nullifier h nk cm t :: s) = false :=
    (has_cons_of_ne hd).trans hf
  exact a_fresh_nullifier_is_accepted hf'

theorem both_honest_spends_land (h : Compress D) {nk cm cm' t t' : D} {s : List D}
    (hne : cm ≠ cm') (hf0 : has (Key.nullifier h nk cm t) s = false)
    (hf1 : has (Key.nullifier h nk cm' t') s = false) :
    insertAll [Key.nullifier h nk cm t, Key.nullifier h nk cm' t'] s =
      some (Key.nullifier h nk cm' t' :: Key.nullifier h nk cm t :: s) := by
  have e0 := a_fresh_nullifier_is_accepted hf0
  have e1 := an_honest_second_spend_is_accepted h hne e0 hf1
  have step0 : insertAll [Key.nullifier h nk cm t, Key.nullifier h nk cm' t'] s =
      insertAll [Key.nullifier h nk cm' t'] (Key.nullifier h nk cm t :: s) :=
    (congrArg (fun o => Option.bind o (fun s' => insertAll [Key.nullifier h nk cm' t'] s'))
      e0).trans rfl
  have step1 : insertAll [Key.nullifier h nk cm' t'] (Key.nullifier h nk cm t :: s) =
      some (Key.nullifier h nk cm' t' :: Key.nullifier h nk cm t :: s) :=
    (congrArg (fun o => Option.bind o (fun s' => insertAll [] s')) e1).trans rfl
  exact step0.trans step1

/-- a nullifier under another key never blocks the owner's -/
theorem a_foreign_key_does_not_block (h : Compress D) {nk nk' cm t : D} (hne : nk ≠ nk') :
    has (Key.nullifier h nk cm t) [Key.nullifier h nk' cm t] = false := by
  have hd : Key.nullifier h nk' cm t ≠ Key.nullifier h nk cm t :=
    Key.the_nullifier_needs_the_key h (Ne.symm hne)
  exact (has_cons_of_ne hd).trans rfl

/-! a concrete set over Nat -/

theorem five_joins_the_set : Nullifier.insert (5 : Nat) [1, 2, 3] = some [5, 1, 2, 3] := by
  decide

theorem two_is_refused : Nullifier.insert (2 : Nat) [1, 2, 3] = none := by decide

theorem the_set_refuses_exactly_its_members :
    ∀ n < 8, (Nullifier.insert n [1, 2, 3]).isNone = has n [1, 2, 3] := by decide

theorem a_sequence_of_fresh_inserts :
    insertAll ([4, 5, 6] : List Nat) [1, 2, 3] = some [6, 5, 4, 1, 2, 3] := by decide

theorem a_repeat_inside_a_batch_is_refused :
    insertAll ([4, 5, 4] : List Nat) [1, 2, 3] = none := by decide

theorem an_old_value_inside_a_batch_is_refused :
    insertAll ([4, 2] : List Nat) [1, 2, 3] = none := by decide

theorem the_empty_batch_changes_nothing :
    insertAll ([] : List Nat) [1, 2, 3] = some [1, 2, 3] := by decide

theorem after_the_batch_every_value_is_refused :
    ∀ n ∈ ([6, 5, 4, 1, 2, 3] : List Nat), Nullifier.insert n [6, 5, 4, 1, 2, 3] = none := by
  decide

end Shield.Nullifier
