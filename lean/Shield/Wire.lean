-- NONOS Operating System (AGPL-3.0-or-later)
import Shield.Layout
import Shield.Wire.Slices

/-!
The strict proof reader in proof_wire/read_rounds.rs and StarkProofReader.sol, at the byte
level. A proof is a list of bytes, every read is a bounded slice, and the reader accepts
exactly the length the layout derives. Field words are refused unless canonical.
-/

namespace Shield.Wire

/-! ## Strictness -/

/-- The reader accepts exactly the derived length. -/
def strict (expected : Nat) (b : List Nat) : Prop := b.length = expected

instance (e : Nat) (b : List Nat) : Decidable (strict e b) := Nat.decEq b.length e

theorem one_more_byte_is_not_strict (e x : Nat) (b : List Nat) (h : strict e b) :
    ¬ strict e (b ++ [x]) := by
  intro h'
  unfold strict at h h'
  rw [List.length_append, List.length_cons, List.length_nil] at h'
  omega

theorem any_suffix_is_not_strict (e : Nat) (b t : List Nat) (h : strict e b) (ht : t ≠ []) :
    ¬ strict e (b ++ t) := by
  intro h'
  unfold strict at h h'
  rw [List.length_append] at h'
  cases t with
  | nil => exact ht rfl
  | cons y ys =>
    rw [List.length_cons] at h'
    omega

theorem a_prefix_has_its_length (e k : Nat) (b : List Nat) (h : strict e b) (hk : k ≤ e) :
    (b.take k).length = k := by
  unfold strict at h
  rw [List.length_take, h]
  exact Nat.min_eq_left hk

theorem a_proper_prefix_is_not_strict (e k : Nat) (b : List Nat) (h : strict e b) (hk : k < e) :
    ¬ strict e (b.take k) := by
  intro h'
  unfold strict at h'
  rw [a_prefix_has_its_length e k b h (by omega)] at h'
  omega

theorem strict_is_one_length (e : Nat) (a b : List Nat) (ha : strict e a) (hb : strict e b) :
    a.length = b.length := by
  unfold strict at ha hb
  omega

theorem strict_at_the_shipped_total (b : List Nat) :
    strict (Shield.Layout.total Shield.Layout.shippedFour) b ↔ b.length = 112436 := by
  unfold strict
  rw [Shield.Layout.shipped_four_closes]

/-- The artifact with one trailing byte. -/
theorem a_trailing_byte_is_refused (b : List Nat) (h : b.length = 112437) :
    ¬ strict (Shield.Layout.total Shield.Layout.shippedFour) b := by
  intro h'
  unfold strict at h'
  rw [Shield.Layout.shipped_four_closes] at h'
  omega

/-- The artifact with its last byte cut. -/
theorem a_truncated_artifact_is_refused (b : List Nat) (h : b.length = 112435) :
    ¬ strict (Shield.Layout.total Shield.Layout.shippedFour) b := by
  intro h'
  unfold strict at h'
  rw [Shield.Layout.shipped_four_closes] at h'
  omega

theorem strict_examples :
    strict 3 [1, 2, 3] ∧ ¬ strict 3 [1, 2] ∧ ¬ strict 3 [1, 2, 3, 0] := by decide

/-! ## Length prefixes -/

/-- A count of `w`-byte items is read only when the bytes are there. -/
def pathFits (remaining count w : Nat) : Prop := count * w ≤ remaining

instance (r c w : Nat) : Decidable (pathFits r c w) := Nat.decLe (c * w) r

theorem an_oversized_count_is_refused : ¬ pathFits 100 5 24 := by decide

theorem a_shipped_path_fits : pathFits 720 29 24 := by decide

theorem a_shipped_path_is_696_bytes : 29 * 24 = 696 := by decide

theorem the_largest_count_never_fits_the_artifact : ¬ pathFits 112436 4294967295 24 := by
  decide

theorem one_digest_past_the_end_is_refused : ¬ pathFits 695 29 24 := by decide

theorem fits_is_monotone (r r' c w : Nat) (h : pathFits r c w) (hr : r ≤ r') :
    pathFits r' c w := by
  unfold pathFits at *
  omega

theorem a_smaller_count_still_fits (r c c' w : Nat) (h : pathFits r c w) (hc : c' ≤ c) :
    pathFits r c' w := by
  obtain ⟨d, rfl⟩ : ∃ d, c = c' + d := ⟨c - c', by omega⟩
  unfold pathFits at *
  rw [Nat.add_mul] at h
  omega

theorem an_oversized_count_is_refused_in_general (r c w : Nat) (h : r < c * w) :
    ¬ pathFits r c w := by
  unfold pathFits
  omega

/-- The path under every non-FRI tree: a count and 29 digests. -/
theorem the_shipped_path_is_the_perm_stride :
    Shield.Layout.pathBytes Shield.Layout.shippedFour 29 = 700 ∧
    Shield.Layout.permStride Shield.Layout.shippedFour = 700 := by decide

/-! ## Section reads at the shippedFour bases -/

/-- FRI: the count, twelve queries, the grind nonce. -/
theorem fri_section_lands_on_cons : 9760 + 4 + 12 * 3580 + 8 = 52732 := by decide

/-- Consistency: the count and twelve openings. -/
theorem cons_section_lands_on_sidecar : 52732 + 4 + 12 * 2464 = 82304 := by decide

/-- Sidecar: the count, 119 periodic values, twelve openings. -/
theorem sidecar_section_lands_on_perm : 82304 + 4 + 16 * 119 + 12 * 1652 = 104036 := by decide

/-- Permutation: twelve paths, and nothing after them. -/
theorem perm_section_lands_on_the_end : 104036 + 12 * 700 = 112436 := by decide

theorem the_literals_are_the_layout :
    Shield.Layout.friBase Shield.Layout.shippedFour = 9760 ∧
    Shield.Layout.consBase Shield.Layout.shippedFour = 52732 ∧
    Shield.Layout.sidecarBase Shield.Layout.shippedFour = 82304 ∧
    Shield.Layout.permBase Shield.Layout.shippedFour = 104036 ∧
    Shield.Layout.total Shield.Layout.shippedFour = 112436 :=
  ⟨Shield.Layout.shipped_four_strides.2.1, Shield.Layout.shipped_four_strides.2.2.1,
    Shield.Layout.shipped_four_strides.2.2.2.1, Shield.Layout.shipped_four_strides.2.2.2.2,
    Shield.Layout.shipped_four_closes⟩

/-- The head and the four sections, read in order, cover the artifact once. -/
theorem the_sections_cover_the_artifact :
    ([9760, 4 + 12 * 3580 + 8, 4 + 12 * 2464, 4 + 16 * 119 + 12 * 1652, 12 * 700] : List Nat).foldl
      (· + ·) 0 = 112436 := by decide

/-- The count that opens each section is the query count, read as a word. -/
theorem the_section_count_is_the_query_count :
    readU32 [12, 0, 0, 0] 0 = some Shield.Layout.shippedFour.queries := by decide

/-! ## Encodings and digests -/

/-- Two byte strings hash apart unless they are one string. -/
def digestsDiffer (a b : List Nat) : Prop := a ≠ b

theorem padding_is_a_second_encoding (b : List Nat) : digestsDiffer b (b ++ [0]) := by
  unfold digestsDiffer
  intro h
  have := congrArg List.length h
  rw [List.length_append, List.length_cons, List.length_nil] at this
  omega

theorem any_suffix_is_a_second_encoding (b t : List Nat) (ht : t ≠ []) :
    digestsDiffer b (b ++ t) := by
  unfold digestsDiffer
  intro h
  have := congrArg List.length h
  rw [List.length_append] at this
  cases t with
  | nil => exact ht rfl
  | cons y ys =>
    rw [List.length_cons] at this
    omega

/-- Of a proof and its padded twin, the strict reader accepts at most one. -/
theorem strictness_leaves_one_encoding (e : Nat) (b : List Nat) (h : strict e b) :
    digestsDiffer b (b ++ [0]) ∧ ¬ strict e (b ++ [0]) :=
  ⟨padding_is_a_second_encoding b, one_more_byte_is_not_strict e 0 b h⟩

end Shield.Wire
