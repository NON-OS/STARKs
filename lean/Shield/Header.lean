-- NONOS Operating System (AGPL-3.0-or-later)
import Shield.Header.Magic
/-!
The forty byte header an artifact carries: magic, format, protocol, and a
hash of the parameter set. The parameter set has fourteen fields and its
preimage starts with a domain tag. Mirrors proof_wire/header.rs.
-/

namespace Shield.Header

theorem de64_le64 (x : Nat) (h : x < 18446744073709551616) : de64 (le64 x) = x := by
  simp only [le64, de64]
  have h0 := Nat.div_add_mod x 256
  have h1 := Nat.div_add_mod (x / 256) 256
  have h2 := Nat.div_add_mod (x / 65536) 256
  have h3 := Nat.div_add_mod (x / 16777216) 256
  have h4 := Nat.div_add_mod (x / 4294967296) 256
  have h5 := Nat.div_add_mod (x / 1099511627776) 256
  have h6 := Nat.div_add_mod (x / 281474976710656) 256
  have e1 : x / 256 / 256 = x / 65536 := Nat.div_div_eq_div_mul x 256 256
  have e2 : x / 65536 / 256 = x / 16777216 := Nat.div_div_eq_div_mul x 65536 256
  have e3 : x / 16777216 / 256 = x / 4294967296 := Nat.div_div_eq_div_mul x 16777216 256
  have e4 : x / 4294967296 / 256 = x / 1099511627776 := Nat.div_div_eq_div_mul x 4294967296 256
  have e5 : x / 1099511627776 / 256 = x / 281474976710656 :=
    Nat.div_div_eq_div_mul x 1099511627776 256
  have e6 : x / 281474976710656 / 256 = x / 72057594037927936 :=
    Nat.div_div_eq_div_mul x 281474976710656 256
  have h7 : x / 72057594037927936 < 256 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    omega
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  rw [e5] at h5
  rw [e6] at h6
  rw [Nat.mod_eq_of_lt h7]
  omega

theorem le64_injective (x y : Nat) (hx : x < 18446744073709551616)
    (hy : y < 18446744073709551616) (h : le64 x = le64 y) : x = y := by
  have := congrArg de64 h
  rw [de64_le64 x hx, de64_le64 y hy] at this
  exact this

/-! the parameter set -/

structure ParamSet where
  nQueries : Nat
  grindBits : Nat
  extraBlowupBits : Nat
  friFoldLog : Nat
  friStopLog : Nat
  digestBytes : Nat
  traceWidth : Nat
  nPeriodic : Nat
  logTraceLen : Nat
  constraintDegree : Nat
  windowSize : Nat
  numTransition : Nat
  nBoundary : Nat
  cosetShift : Nat
  deriving DecidableEq

/-- NOX_PARAMS_V1 -/
def domain : List Nat := [78, 79, 88, 95, 80, 65, 82, 65, 77, 83, 95, 86, 49]

theorem domain_is_thirteen_bytes : domain.length = 13 := by decide

/-- the tag, thirteen u32 little endian, the shift as a u64 -/
def preimage (p : ParamSet) : List Nat :=
  domain ++ le32 p.nQueries ++ le32 p.grindBits ++ le32 p.extraBlowupBits ++
    le32 p.friFoldLog ++ le32 p.friStopLog ++ le32 p.digestBytes ++ le32 p.traceWidth ++
    le32 p.nPeriodic ++ le32 p.logTraceLen ++ le32 p.constraintDegree ++ le32 p.windowSize ++
    le32 p.numTransition ++ le32 p.nBoundary ++ le64 p.cosetShift

theorem preimage_length (p : ParamSet) : (preimage p).length = 73 := by
  simp [preimage, domain, le32, le64]

theorem the_tag_leads (p : ParamSet) : (preimage p).take 13 = domain := by
  simp [preimage, domain]

/-- the shipped settlement point, boundaries recovered from the prover's z -/
def shipped : ParamSet :=
  { nQueries := 12, grindBits := 32, extraBlowupBits := 7, friFoldLog := 2, friStopLog := 8,
    digestBytes := 24, traceWidth := 41, nPeriodic := 119, logTraceLen := 18,
    constraintDegree := 8, windowSize := 2, numTransition := 37, nBoundary := 723,
    cosetShift := 7 }

theorem shipped_coefficients : shipped.numTransition + shipped.nBoundary = 760 := by decide

/-- every field moves the preimage: the smallest change each admits -/
theorem every_field_moves_the_preimage :
    preimage { shipped with nQueries := 13 } ≠ preimage shipped ∧
    preimage { shipped with grindBits := 33 } ≠ preimage shipped ∧
    preimage { shipped with extraBlowupBits := 8 } ≠ preimage shipped ∧
    preimage { shipped with friFoldLog := 3 } ≠ preimage shipped ∧
    preimage { shipped with friStopLog := 9 } ≠ preimage shipped ∧
    preimage { shipped with digestBytes := 25 } ≠ preimage shipped ∧
    preimage { shipped with traceWidth := 42 } ≠ preimage shipped := by decide

theorem every_field_moves_the_preimage_continued :
    preimage { shipped with nPeriodic := 120 } ≠ preimage shipped ∧
    preimage { shipped with logTraceLen := 19 } ≠ preimage shipped ∧
    preimage { shipped with constraintDegree := 9 } ≠ preimage shipped ∧
    preimage { shipped with windowSize := 3 } ≠ preimage shipped ∧
    preimage { shipped with numTransition := 38 } ≠ preimage shipped ∧
    preimage { shipped with nBoundary := 724 } ≠ preimage shipped ∧
    preimage { shipped with cosetShift := 8 } ≠ preimage shipped := by decide

/-- the wrong boundary count that sat in the fixture for a day -/
theorem a_guessed_boundary_count_is_a_different_identity :
    preimage { shipped with nBoundary := 3 } ≠ preimage shipped := by decide

/-- the untagged encoding is not a suffix-free identity: it is the preimage with the tag gone -/
theorem the_tag_is_what_separates_the_encoding (p : ParamSet) :
    (preimage p).drop 13 ≠ preimage p := by
  intro h
  have := congrArg List.length h
  rw [List.length_drop, preimage_length] at this
  omega

end Shield.Header
