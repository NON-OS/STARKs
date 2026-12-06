-- NONOS Operating System (AGPL-3.0-or-later)


/-! The first declarations of `Shield.Publics`, which imports this file: `logT` to `canonical`. -/

namespace Shield.Publics

/-! the region -/

def logT : Nat := 5
def rows : Nat := 2 ^ logT
def count : Nat := 32

theorem the_region_holds_every_word : rows = count := by decide

theorem the_region_is_32_rows : rows = 32 := by decide

/-! the layout -/

inductive Field
  | noteRoot
  | assocRoot
  | nullifier0
  | nullifier1
  | outCm0
  | outCm1
  | publicAmount
  | fee
  | assetId
  | clearingPrice
  | recipient
  deriving DecidableEq

def width : Field → Nat
  | .noteRoot | .assocRoot | .nullifier0 | .nullifier1 | .outCm0 | .outCm1 => 4
  | .publicAmount | .fee | .assetId | .clearingPrice => 1
  | .recipient => 4

def layout : List Field :=
  [.noteRoot, .assocRoot, .nullifier0, .nullifier1, .outCm0, .outCm1, .publicAmount, .fee,
   .assetId, .clearingPrice, .recipient]

def widths : List Nat := [4, 4, 4, 4, 4, 4, 1, 1, 1, 1, 4]

def sum : List Nat → Nat
  | [] => 0
  | w :: ws => w + sum ws

theorem the_widths_are_the_layout : layout.map width = widths := by decide

theorem the_widths_sum_to_the_count : sum widths = 32 := by decide

theorem the_widths_fill_the_region : sum widths = rows := by decide

theorem eleven_fields : widths.length = 11 := by decide

theorem seven_digests_and_four_scalars :
    (widths.filter (· == 4)).length = 7 ∧ (widths.filter (· == 1)).length = 4 := by decide

theorem sum_append (a b : List Nat) : sum (a ++ b) = sum a + sum b := by
  induction a with
  | nil => simp only [List.nil_append, sum, Nat.zero_add]
  | cons x xs ih =>
    show x + sum (xs ++ b) = x + sum xs + sum b
    rw [ih]
    omega

/-! offsets -/

/-- the starting word of each field, counted from `acc` -/
def offsetsFrom (acc : Nat) : List Nat → List Nat
  | [] => []
  | w :: ws => acc :: offsetsFrom (acc + w) ws

def offsets (l : List Nat) : List Nat := offsetsFrom 0 l

theorem the_offsets : offsets widths = [0, 4, 8, 12, 16, 20, 24, 25, 26, 27, 28] := by decide

theorem offsets_from_length (l : List Nat) : ∀ acc, (offsetsFrom acc l).length = l.length := by
  induction l with
  | nil => intro acc; rfl
  | cons w ws ih => intro acc; simp only [offsetsFrom, List.length_cons, ih]

theorem offsets_length (l : List Nat) : (offsets l).length = l.length := offsets_from_length l 0

theorem offsets_start_at_zero (w : Nat) (l : List Nat) : (offsets (w :: l)).head? = some 0 := rfl

/-- starting later shifts every offset -/
theorem offsets_shift (b : Nat) (l : List Nat) :
    ∀ a, offsetsFrom (a + b) l = (offsetsFrom a l).map (· + b) := by
  induction l with
  | nil => intro a; rfl
  | cons x xs ih =>
    intro a
    show (a + b) :: offsetsFrom (a + b + x) xs = (a + b) :: (offsetsFrom (a + x) xs).map (· + b)
    rw [Nat.add_right_comm, ih (a + x)]

/-- a field appended at the end starts where the sum of the others ends -/
theorem offsets_snoc (w : Nat) (l : List Nat) :
    ∀ a, offsetsFrom a (l ++ [w]) = offsetsFrom a l ++ [a + sum l] := by
  induction l with
  | nil => intro a; rfl
  | cons x xs ih =>
    intro a
    show a :: offsetsFrom (a + x) (xs ++ [w]) =
      a :: (offsetsFrom (a + x) xs ++ [a + (x + sum xs)])
    rw [ih (a + x), Nat.add_assoc]

theorem the_last_field_ends_at_the_sum :
    (offsets widths).getLast? = some 28 ∧ widths.getLast? = some 4 ∧ 28 + 4 = sum widths := by
  decide

theorem every_offset_is_inside_the_region : ∀ o ∈ offsets widths, o < count := by decide

/-! offsets by name -/

def offset : Field → Nat
  | .noteRoot => 0
  | .assocRoot => 4
  | .nullifier0 => 8
  | .nullifier1 => 12
  | .outCm0 => 16
  | .outCm1 => 20
  | .publicAmount => 24
  | .fee => 25
  | .assetId => 26
  | .clearingPrice => 27
  | .recipient => 28

theorem the_named_offsets_are_the_offsets : layout.map offset = offsets widths := by decide

theorem every_field_fits : ∀ f ∈ layout, offset f + width f ≤ count := by decide

theorem no_two_fields_overlap :
    ∀ f ∈ layout, ∀ g ∈ layout, f ≠ g →
      offset f + width f ≤ offset g ∨ offset g + width g ≤ offset f := by decide

/-- the field a word belongs to -/
def locate (i : Nat) : Option Field :=
  layout.find? (fun f => decide (offset f ≤ i) && decide (i < offset f + width f))

theorem every_word_has_a_field : ∀ i < 32, (locate i).isSome = true := by decide

theorem no_word_past_the_region : locate 32 = none := by decide

theorem the_scalars :
    locate 24 = some .publicAmount ∧ locate 25 = some .fee ∧ locate 26 = some .assetId ∧
    locate 27 = some .clearingPrice := by decide

theorem the_recipient_is_the_last_four_words :
    locate 28 = some .recipient ∧ locate 31 = some .recipient := by decide

/-! a word is a field element -/

def p : Nat := 18446744069414584321

theorem p_is_goldilocks : p = 2 ^ 64 - 2 ^ 32 + 1 := by decide

def canonical (x : Nat) : Prop := x < p

end Shield.Publics
