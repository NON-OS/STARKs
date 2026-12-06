-- NONOS Operating System (AGPL-3.0-or-later)


/-! The first declarations of `Shield.Header`, which imports this file: `magic` to `le64_length`. -/

namespace Shield.Header

def magic : List Nat := [78, 79, 88, 80]
/-- 4: the DEEP value opens in FRI layer zero.
5: the consistency check runs at FRI's positions and reads FRI's layer-zero opening; the DEEP
root and the per-query DEEP opening leave the wire. -/
def formatVersion : Nat := 5
def protocolVersion : Nat := 1

/-- 4 + 2 + 2 + 32 -/
def headerBytes : Nat := 40

theorem magic_reads_NOXP : magic = [0x4E, 0x4F, 0x58, 0x50] := by decide

theorem header_is_forty_bytes : magic.length + 2 + 2 + 32 = headerBytes := by decide

/-- where the chain reads: permRoot at 40, regionWidth at 64 with 24-byte digests -/
theorem the_offsets_the_chain_reads : headerBytes = 40 ∧ headerBytes + 24 = 64 := by decide

structure Header where
  format : Nat
  protocol : Nat
  params : List Nat
  deriving DecidableEq

/-- fail closed: the format, the protocol, and the exact parameter identity -/
def accepts (expected : List Nat) (h : Header) : Prop :=
  h.format = formatVersion ∧ h.protocol = protocolVersion ∧ h.params = expected

instance (e : List Nat) (h : Header) : Decidable (accepts e h) := by
  unfold accepts; infer_instance

theorem a_foreign_format_is_refused (e p : List Nat) (f : Nat) (hf : f ≠ formatVersion) :
    ¬ accepts e ⟨f, protocolVersion, p⟩ := fun h => hf h.1

theorem a_foreign_protocol_is_refused (e p : List Nat) (v : Nat) (hv : v ≠ protocolVersion) :
    ¬ accepts e ⟨formatVersion, v, p⟩ := fun h => hv h.2.1

theorem a_wrong_parameter_set_is_refused (e p : List Nat) (hp : p ≠ e) :
    ¬ accepts e ⟨formatVersion, protocolVersion, p⟩ := fun h => hp h.2.2

theorem accepted_means_every_identity_matched (e : List Nat) (h : Header) (ha : accepts e h) :
    h = ⟨formatVersion, protocolVersion, e⟩ := by
  obtain ⟨h1, h2, h3⟩ := ha
  cases h
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

/-! little endian words -/

def le32 (x : Nat) : List Nat :=
  [x % 256, x / 256 % 256, x / 65536 % 256, x / 16777216 % 256]

def de32 : List Nat → Nat
  | [a, b, c, d] => a + 256 * b + 65536 * c + 16777216 * d
  | _ => 0

theorem le32_length (x : Nat) : (le32 x).length = 4 := rfl

theorem de32_le32 (x : Nat) (h : x < 4294967296) : de32 (le32 x) = x := by
  simp only [le32, de32]
  have h0 := Nat.div_add_mod x 256
  have h1 := Nat.div_add_mod (x / 256) 256
  have h2 := Nat.div_add_mod (x / 65536) 256
  have e1 : x / 256 / 256 = x / 65536 := Nat.div_div_eq_div_mul x 256 256
  have e2 : x / 65536 / 256 = x / 16777216 := Nat.div_div_eq_div_mul x 65536 256
  have h3 : x / 16777216 < 256 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    omega
  rw [e1] at h1
  rw [e2] at h2
  rw [Nat.mod_eq_of_lt h3]
  omega

theorem le32_injective (x y : Nat) (hx : x < 4294967296) (hy : y < 4294967296)
    (h : le32 x = le32 y) : x = y := by
  have := congrArg de32 h
  rw [de32_le32 x hx, de32_le32 y hy] at this
  exact this

def le64 (x : Nat) : List Nat :=
  [x % 256, x / 256 % 256, x / 65536 % 256, x / 16777216 % 256,
   x / 4294967296 % 256, x / 1099511627776 % 256, x / 281474976710656 % 256,
   x / 72057594037927936 % 256]

def de64 : List Nat → Nat
  | [a, b, c, d, e, f, g, h] =>
    a + 256 * b + 65536 * c + 16777216 * d + 4294967296 * e + 1099511627776 * f +
      281474976710656 * g + 72057594037927936 * h
  | _ => 0

theorem le64_length (x : Nat) : (le64 x).length = 8 := rfl

end Shield.Header
