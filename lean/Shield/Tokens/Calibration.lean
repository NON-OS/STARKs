-- NONOS Operating System (AGPL-3.0-or-later)


/-! The first sections of `Shield.Tokens`, which imports this file: the calibration point; the calldata actually sent; small and large lengths. -/

namespace Shield.Tokens

def shippedNonZero : Nat := 109933
def shippedTotal : Nat := 112436

def cap : Nat := 16777216
def base : Nat := 21000

/-- a zero byte is one token, anything else four -/
def tokens (z nz : Nat) : Nat := z + 4 * nz

/-- nonzero bytes a proof of this length is assumed to carry -/
def nonZeroOf (len : Nat) : Nat := len * shippedNonZero / shippedTotal

def zeroOf (len : Nat) : Nat := len - nonZeroOf len

def tokensOf (len : Nat) : Nat := (len - nonZeroOf len) + 4 * nonZeroOf len

/-- execution left under the cap after base and calldata -/
def budget (t : Nat) : Nat := cap - base - 4 * t

def budgetOf (len : Nat) : Nat := budget (tokensOf len)

/-! ## The calibration point -/

theorem shipped_zero : shippedTotal - shippedNonZero = 2503 := by decide

theorem nonZero_at_calibration : nonZeroOf 112436 = 109933 := by decide

theorem zero_at_calibration : zeroOf 112436 = 2503 := by decide

theorem tokens_at_calibration : tokensOf 112436 = 442235 := by decide

theorem estimate_matches_the_count : tokensOf 112436 = tokens 2503 109933 := by decide

theorem calldata_gas_at_calibration : 4 * tokensOf 112436 = 1768940 := by decide

theorem shipped_budget : budgetOf 112436 = 14987276 := by decide

theorem shipped_budget_partitions_the_cap :
    base + 4 * tokensOf 112436 + budgetOf 112436 = cap := by
  decide

/-! ## The calldata actually sent -/

def calldataLen : Nat := 113828
def measuredZero : Nat := 3662
def measuredNonZero : Nat := 110166

theorem measured_bytes : measuredZero + measuredNonZero = calldataLen := by decide

theorem measured_tokens : tokens measuredZero measuredNonZero = 444326 := by decide

theorem estimated_nonZero : nonZeroOf calldataLen = 111294 := by decide

theorem estimated_zero : zeroOf calldataLen = 2534 := by decide

theorem estimated_tokens : tokensOf calldataLen = 447710 := by decide

/-- the ABI words carry more zeros than the proof, so the estimate runs high -/
theorem estimate_over_measured :
    tokensOf calldataLen = 447710 ∧ tokens measuredZero measuredNonZero = 444326 ∧
      tokensOf calldataLen - tokens measuredZero measuredNonZero = 3384 := by
  decide

theorem nonZero_overcount : nonZeroOf calldataLen - measuredNonZero = 1128 := by decide

theorem zero_undercount : measuredZero - zeroOf calldataLen = 1128 := by decide

theorem estimated_budget : budgetOf calldataLen = 14965376 := by decide

theorem measured_budget : budget (tokens measuredZero measuredNonZero) = 14978912 := by decide

/-- the estimate is conservative: it never promises more execution than was there -/
theorem estimate_is_conservative :
    budgetOf calldataLen ≤ budget (tokens measuredZero measuredNonZero) := by decide

theorem conservative_by :
    budget (tokens measuredZero measuredNonZero) - budgetOf calldataLen = 13536 := by
  decide

/-! ## Small and large lengths -/

theorem empty : tokensOf 0 = 0 := by decide

theorem one_byte : nonZeroOf 1 = 0 ∧ tokensOf 1 = 1 := by decide

theorem a_thousand_bytes : nonZeroOf 1000 = 977 ∧ tokensOf 1000 = 3931 := by decide

theorem recursion_sized : tokensOf 24224 = 95276 := by decide

theorem size_ceiling : tokensOf 131072 = 515534 := by decide

/-- a proof at the size ceiling still leaves over 14.2M of execution -/
theorem size_ceiling_budget : budgetOf 131072 = 14694080 ∧ 14200000 < budgetOf 131072 := by
  decide

/-- even with every byte nonzero the ceiling leaves over 14.6M -/
theorem size_ceiling_dense_budget : budget (tokens 0 131072) = 14659064 := by decide

end Shield.Tokens
