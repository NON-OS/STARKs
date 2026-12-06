-- NONOS Operating System (AGPL-3.0-or-later)


/-! The first sections of `Shield.Read.Bytes`, which imports this file: the one bounds check; widths. -/

namespace Shield.Read

/-- the Goldilocks modulus; a field word at or above it is refused -/
def p : Nat := 18446744069414584321

/-- the kept bytes of a digest -/
def digestBytes : Nat := 24

theorem p_is_goldilocks : p = 2 ^ 64 - 2 ^ 32 + 1 := by decide

/-- a value and the offset after it, or nothing -/
abbrev Step (α : Type) := Option (α × Nat)

/-- run a read, then the rest from where it ended -/
def andThen {α β : Type} (x : Step α) (k : α → Nat → Step β) : Step β :=
  match x with
  | none => none
  | some (a, j) => k a j

theorem andThen_some {α β : Type} {x : Step α} {k : α → Nat → Step β} {r : β × Nat} :
    andThen x k = some r ↔ ∃ a j, x = some (a, j) ∧ k a j = some r := by
  cases x with
  | none =>
    constructor
    · intro h; cases h
    · intro ⟨_, _, h, _⟩; cases h
  | some v =>
    obtain ⟨a, j⟩ := v
    constructor
    · intro h; exact ⟨a, j, rfl, h⟩
    · intro ⟨a', j', h1, h2⟩
      cases h1
      exact h2

theorem andThen_none {α β : Type} (k : α → Nat → Step β) : andThen none k = none := rfl

/-! ## The one bounds check -/

/-- `n` bytes at `i`, refused when they would run past the end -/
def take (b : ByteArray) (n i : Nat) : Step ByteArray :=
  if i + n ≤ b.size then some (b.extract i (i + n), i + n) else none

theorem take_some {b : ByteArray} {n i j : Nat} {v : ByteArray} (h : take b n i = some (v, j)) :
    j = i + n ∧ j ≤ b.size := by
  unfold take at h
  by_cases hle : i + n ≤ b.size
  · rw [if_pos hle] at h
    cases h
    exact ⟨rfl, hle⟩
  · rw [if_neg hle] at h
    cases h

theorem take_bound (b : ByteArray) (n i : Nat) (h : b.size < i + n) : take b n i = none := by
  unfold take
  rw [if_neg (by omega)]

/-! ## Widths -/

/-- a read that always advances by `w` of what it read, and never past the end -/
def Exact {α : Type} (b : ByteArray) (s : Nat → Step α) (w : α → Nat) : Prop :=
  ∀ i a j, s i = some (a, j) → j = i + w a ∧ j ≤ b.size

theorem take_exact (b : ByteArray) (n : Nat) : Exact b (take b n) (fun _ => n) :=
  fun _ _ _ h => take_some h

/-- little-endian, `n` bytes from `i` -/
@[irreducible] def le (b : ByteArray) (i : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (b.get! i).toNat + 256 * le b (i + 1) n

def u32 (b : ByteArray) (i : Nat) : Step Nat :=
  andThen (take b 4 i) fun _ j => some (le b i 4, j)

def u64 (b : ByteArray) (i : Nat) : Step Nat :=
  andThen (take b 8 i) fun _ j => some (le b i 8, j)

/-- a field word, refused at or above the modulus: two encodings of one value hash apart -/
def fp (b : ByteArray) (i : Nat) : Step Nat :=
  andThen (u64 b i) fun v j => if v < p then some (v, j) else none

def fp2 (b : ByteArray) (i : Nat) : Step (Nat × Nat) :=
  andThen (fp b i) fun a j => andThen (fp b j) fun c k => some ((a, c), k)

def digest (b : ByteArray) (i : Nat) : Step ByteArray := take b digestBytes i

theorem u32_exact (b : ByteArray) : Exact b (u32 b) (fun _ => 4) := by
  intro i a j h
  try dsimp only
  unfold u32 at h
  rw [andThen_some] at h
  obtain ⟨_, j1, h1, h2⟩ := h
  have e := (Prod.mk.inj (Option.some.inj h2)).2
  subst e
  exact take_some h1

theorem u64_exact (b : ByteArray) : Exact b (u64 b) (fun _ => 8) := by
  intro i a j h
  try dsimp only
  unfold u64 at h
  rw [andThen_some] at h
  obtain ⟨_, j1, h1, h2⟩ := h
  have e := (Prod.mk.inj (Option.some.inj h2)).2
  subst e
  exact take_some h1

theorem fp_exact (b : ByteArray) : Exact b (fp b) (fun _ => 8) := by
  intro i a j h
  try dsimp only
  unfold fp at h
  rw [andThen_some] at h
  obtain ⟨v, j1, h1, h2⟩ := h
  by_cases hv : v < p
  · rw [if_pos hv] at h2
    cases h2
    exact u64_exact b i _ _ h1
  · rw [if_neg hv] at h2
    cases h2

/-- every field word the reader returns is canonical -/
theorem fp_canonical {b : ByteArray} {i j v : Nat} (h : fp b i = some (v, j)) : v < p := by
  unfold fp at h
  rw [andThen_some] at h
  obtain ⟨v', _, _, h2⟩ := h
  by_cases hv : v' < p
  · rw [if_pos hv] at h2
    cases h2
    exact hv
  · rw [if_neg hv] at h2
    cases h2

theorem fp2_exact (b : ByteArray) : Exact b (fp2 b) (fun _ => 16) := by
  intro i a j h
  try dsimp only
  unfold fp2 at h
  rw [andThen_some] at h
  obtain ⟨x, j1, h1, h2⟩ := h
  rw [andThen_some] at h2
  obtain ⟨y, j2, h3, h4⟩ := h2
  cases h4
  have e1 := fp_exact b i x j1 h1
  have e2 := fp_exact b j1 y j h3
  try dsimp only at e1 e2
  exact ⟨by omega, e2.2⟩

theorem fp2_canonical {b : ByteArray} {i j x y : Nat} (h : fp2 b i = some ((x, y), j)) :
    x < p ∧ y < p := by
  unfold fp2 at h
  rw [andThen_some] at h
  obtain ⟨x', j1, h1, h2⟩ := h
  rw [andThen_some] at h2
  obtain ⟨y', _, h3, h4⟩ := h2
  cases h4
  exact ⟨fp_canonical h1, fp_canonical h3⟩

theorem digest_exact (b : ByteArray) : Exact b (digest b) (fun _ => digestBytes) :=
  take_exact b digestBytes

end Shield.Read
