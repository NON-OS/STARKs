-- NONOS Operating System (AGPL-3.0-or-later)


/-! The first declarations of `Shield.Cost`, which imports this file: `Model` to `the_old_verifier_ratio`. -/

namespace Shield.Cost

/-- gas per unit of each kind of work -/
structure Model where
  node : Nat
  fp2Mul : Nat
  rowValue : Nat
  transitionPerDegree : Nat
  deepTerm : Nat
  fold : Nat
  fixed : Nat

def default : Model :=
  { node := 60, fp2Mul := 40, rowValue := 20, transitionPerDegree := 40, deepTerm := 60,
    fold := 500, fixed := 200000 }

/-- what one query touches -/
structure Shape where
  nodes : Nat
  deepTerms : Nat
  transitions : Nat
  degree : Nat
  width : Nat
  window : Nat
  folds : Nat
  finalCoeffs : Nat

def merkle (m : Model) (s : Shape) : Nat := s.nodes * m.node
def deep (m : Model) (s : Shape) : Nat := s.deepTerms * m.deepTerm
def transitions (m : Model) (s : Shape) : Nat := s.transitions * s.degree * m.transitionPerDegree
def row (m : Model) (s : Shape) : Nat := s.width * s.window * m.rowValue
def folds (m : Model) (s : Shape) : Nat := s.folds * m.fold
def horner (m : Model) (s : Shape) : Nat := s.finalCoeffs * m.fp2Mul

def query (m : Model) (s : Shape) : Nat :=
  merkle m s + deep m s + transitions m s + row m s + folds m s + horner m s

def verify (m : Model) (s : Shape) (q : Nat) : Nat := m.fixed + q * query m s

theorem query_expands (m : Model) (a d t g w v f c : Nat) :
    query m ⟨a, d, t, g, w, v, f, c⟩ =
      a * m.node + d * m.deepTerm + t * g * m.transitionPerDegree + w * v * m.rowValue +
        f * m.fold + c * m.fp2Mul := rfl

theorem the_default_prices :
    default.node = 60 ∧ default.fp2Mul = 40 ∧ default.rowValue = 20 ∧
    default.transitionPerDegree = 40 ∧ default.deepTerm = 60 ∧ default.fold = 500 ∧
    default.fixed = 200000 := by decide

/-! the shipped shape -/

def shipped : Shape :=
  { nodes := 277, deepTerms := 202, transitions := 37, degree := 8, width := 41, window := 2,
    folds := 6, finalCoeffs := 512 }

theorem shipped_merkle : merkle default shipped = 16620 := by decide
theorem shipped_deep : deep default shipped = 12120 := by decide
theorem shipped_transitions : transitions default shipped = 11840 := by decide
theorem shipped_row : row default shipped = 1640 := by decide
theorem shipped_folds : folds default shipped = 3000 := by decide
theorem shipped_horner : horner default shipped = 20480 := by decide

theorem shipped_query : query default shipped = 65700 := by decide

theorem the_terms_add_up :
    16620 + 12120 + 11840 + 1640 + 3000 + 20480 = query default shipped := by decide

theorem shipped_verify_at_twelve : verify default shipped 12 = 988400 := by decide

theorem the_queries_at_twelve : 12 * query default shipped = 788400 := by decide

theorem the_fixed_work_is_over_a_fifth_of_the_model :
    verify default shipped 12 - default.fixed = 788400 ∧
    5 * default.fixed > verify default shipped 12 := by decide

/-- Horner leads, then Merkle, then DEEP, transitions, folds, the row -/
theorem the_terms_in_order :
    horner default shipped > merkle default shipped ∧
    merkle default shipped > deep default shipped ∧
    deep default shipped > transitions default shipped ∧
    transitions default shipped > folds default shipped ∧
    folds default shipped > row default shipped := by decide

theorem horner_is_under_a_third_of_a_query :
    3 * horner default shipped < query default shipped := by decide

theorem horner_and_merkle_are_over_half :
    2 * (horner default shipped + merkle default shipped) > query default shipped := by decide

theorem the_row_is_under_three_percent :
    100 * row default shipped < 3 * query default shipped := by decide

/-! the model against the measurements -/

def measuredLinear : Nat := 46376
def measuredTotal : Nat := 7783856
def measuredOld : Nat := 54562634

/-- the measured linear work per query comes in under the model -/
theorem measured_linear_is_under_the_model : measuredLinear < query default shipped := by decide

theorem the_model_over_measured_linear : query default shipped - measuredLinear = 19324 := by
  decide

/-- the measured total is more than seven models and under eight -/
theorem measured_total_is_over_seven_models :
    7 * verify default shipped 12 < measuredTotal ∧
    measuredTotal < 8 * verify default shipped 12 := by decide

theorem what_the_model_leaves_out : measuredTotal - verify default shipped 12 = 6795456 := by
  decide

theorem thirty_two_queries : 32 * query default shipped = 2102400 := by decide

theorem verify_at_thirty_two : verify default shipped 32 = 2302400 := by decide

/-- the old verifier ran 32 queries at between 25 and 26 times the model -/
theorem the_old_verifier_ratio :
    25 * (32 * query default shipped) < measuredOld ∧
    measuredOld < 26 * (32 * query default shipped) := by decide

end Shield.Cost
