-- NONOS Operating System (AGPL-3.0-or-later)


/-! The first declarations of `Shield.Intent`, which imports this file: `Digest` to `a_settlement_keeps_its_price_and_recipient`. -/

namespace Shield.Intent

/-- four field words -/
structure Digest where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def Digest.words (x : Digest) : List Nat := [x.a, x.b, x.c, x.d]

def Digest.zero : Digest := ⟨0, 0, 0, 0⟩

structure Intent where
  noteRoot : Digest
  assocRoot : Digest
  nullifier0 : Digest
  nullifier1 : Digest
  outCm0 : Digest
  outCm1 : Digest
  publicAmount : Nat
  fee : Nat
  assetId : Nat
  clearingPrice : Nat
  recipient : Digest

/-- the order `Intent::words` emits -/
def words (i : Intent) : List Nat :=
  i.noteRoot.words ++ i.assocRoot.words ++ i.nullifier0.words ++ i.nullifier1.words ++
    i.outCm0.words ++ i.outCm1.words ++ [i.publicAmount, i.fee, i.assetId, i.clearingPrice] ++
    i.recipient.words

theorem the_intent_is_thirty_two_words (i : Intent) : (words i).length = 32 := rfl

/-! positions -/

def nth : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n

/-- the four words starting at `k` -/
def digestAt (l : List Nat) (k : Nat) : List Nat := (l.drop k).take 4

def positionOfNoteRoot : Nat := 0
def positionOfAssocRoot : Nat := 4
def positionOfNullifier0 : Nat := 8
def positionOfNullifier1 : Nat := 12
def positionOfOutCm0 : Nat := 16
def positionOfOutCm1 : Nat := 20
def positionOfPublicAmount : Nat := 24
def positionOfFee : Nat := 25
def positionOfAssetId : Nat := 26
def positionOfClearingPrice : Nat := 27
def positionOfRecipient : Nat := 28

theorem the_digests_sit_at_their_positions (i : Intent) :
    digestAt (words i) positionOfNoteRoot = i.noteRoot.words ∧
    digestAt (words i) positionOfAssocRoot = i.assocRoot.words ∧
    digestAt (words i) positionOfNullifier0 = i.nullifier0.words ∧
    digestAt (words i) positionOfNullifier1 = i.nullifier1.words ∧
    digestAt (words i) positionOfOutCm0 = i.outCm0.words ∧
    digestAt (words i) positionOfOutCm1 = i.outCm1.words ∧
    digestAt (words i) positionOfRecipient = i.recipient.words :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem the_scalars_sit_at_their_positions (i : Intent) :
    nth (words i) positionOfPublicAmount = some i.publicAmount ∧
    nth (words i) positionOfFee = some i.fee ∧
    nth (words i) positionOfAssetId = some i.assetId ∧
    nth (words i) positionOfClearingPrice = some i.clearingPrice :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- the recipient closes the tuple -/
theorem the_recipient_ends_the_words (i : Intent) :
    positionOfRecipient + 4 = (words i).length := rfl

theorem nothing_sits_past_the_end (i : Intent) : nth (words i) 32 = none := rfl

theorem the_positions_do_not_overlap :
    positionOfNoteRoot + 4 = positionOfAssocRoot ∧
    positionOfAssocRoot + 4 = positionOfNullifier0 ∧
    positionOfNullifier0 + 4 = positionOfNullifier1 ∧
    positionOfNullifier1 + 4 = positionOfOutCm0 ∧
    positionOfOutCm0 + 4 = positionOfOutCm1 ∧
    positionOfOutCm1 + 4 = positionOfPublicAmount ∧
    positionOfPublicAmount + 1 = positionOfFee ∧
    positionOfFee + 1 = positionOfAssetId ∧
    positionOfAssetId + 1 = positionOfClearingPrice ∧
    positionOfClearingPrice + 1 = positionOfRecipient := by decide

/-! the privacy rule -/

def settles (i : Intent) : Prop := i.publicAmount ≠ 0

/-- `publics_region`: settlement fields ride the intent only when value leaves the pool -/
def sanitized (i : Intent) : Intent :=
  { i with
    clearingPrice := if i.publicAmount = 0 then 0 else i.clearingPrice,
    recipient := if i.publicAmount = 0 then Digest.zero else i.recipient }

theorem sanitized_of_transfer (i : Intent) (h : i.publicAmount = 0) :
    sanitized i = { i with clearingPrice := 0, recipient := Digest.zero } := by
  show ({ i with
    clearingPrice := if i.publicAmount = 0 then 0 else i.clearingPrice,
    recipient := if i.publicAmount = 0 then Digest.zero else i.recipient } : Intent) =
    { i with clearingPrice := 0, recipient := Digest.zero }
  rw [if_pos h, if_pos h]

theorem a_transfer_publishes_no_price (i : Intent) (h : i.publicAmount = 0) :
    (sanitized i).clearingPrice = 0 := by
  show (if i.publicAmount = 0 then 0 else i.clearingPrice) = 0
  exact if_pos h

theorem a_transfer_publishes_no_recipient (i : Intent) (h : i.publicAmount = 0) :
    (sanitized i).recipient = Digest.zero := by
  show (if i.publicAmount = 0 then Digest.zero else i.recipient) = Digest.zero
  exact if_pos h

/-- the five settlement words of a transfer are zeros -/
theorem a_transfer_publishes_zero_words (i : Intent) (h : i.publicAmount = 0) :
    (words (sanitized i)).drop positionOfClearingPrice = [0, 0, 0, 0, 0] :=
  (congrArg (fun j => (words j).drop positionOfClearingPrice) (sanitized_of_transfer i h)).trans
    rfl

theorem a_transfer_price_word_is_zero (i : Intent) (h : i.publicAmount = 0) :
    nth (words (sanitized i)) positionOfClearingPrice = some 0 :=
  (congrArg (fun j => nth (words j) positionOfClearingPrice) (sanitized_of_transfer i h)).trans
    rfl

theorem a_settlement_is_untouched (i : Intent) (h : settles i) : sanitized i = i := by
  cases i with
  | mk r0 r1 n0 n1 o0 o1 pa fe ai cp rc =>
    have h' : pa ≠ 0 := h
    show Intent.mk r0 r1 n0 n1 o0 o1 pa fe ai (if pa = 0 then 0 else cp)
      (if pa = 0 then Digest.zero else rc) = Intent.mk r0 r1 n0 n1 o0 o1 pa fe ai cp rc
    rw [if_neg h', if_neg h']

theorem a_settlement_keeps_its_price_and_recipient (i : Intent) (h : settles i) :
    (sanitized i).clearingPrice = i.clearingPrice ∧ (sanitized i).recipient = i.recipient :=
  ⟨congrArg Intent.clearingPrice (a_settlement_is_untouched i h),
   congrArg Intent.recipient (a_settlement_is_untouched i h)⟩

end Shield.Intent
