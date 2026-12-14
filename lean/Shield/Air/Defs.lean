-- NONOS Operating System (AGPL-3.0-or-later)

/-!
The transfer AIR as data. An `E` is an expression over a two-row window:
field constants, the symbolic public words and token flag, cells of the
current and next row, and their sums, differences and products, matching
`air8::shield::expr::E`. A `Rule` is one expression and the index of the row
set it vanishes on. A `Circuit` is the shape, the rules, the periodic columns
and the boundary. `Shield/Air/Generated.lean` holds the one value, emitted
from air8 and diffed by tools/check.sh, so the Lean proofs reason about the
circuit the prover and verifiers use, not a copy of it.
-/

namespace Shield.Air

/-- An expression over the current and next row. -/
inductive E where
  | const (v : Nat)
  | word (i : Nat)
  | flag
  | cur (c : Nat)
  | next (c : Nat)
  | add (a b : E)
  | sub (a b : E)
  | mul (a b : E)
  deriving Repr, DecidableEq

/-- A row rule: the expression vanishes on every row of set `set`. -/
structure Rule where
  expr : E
  set : Nat
  deriving Repr

/-- A boundary: `column` at `row` equals `value`. -/
structure Boundary where
  column : Nat
  row : Nat
  value : Nat
  deriving Repr

/-- The transfer AIR: its shape, row rules, periodic columns and boundary. -/
structure Circuit where
  columns : Nat
  logRows : Nat
  transitions : Nat
  words : Nat
  rowSets : List (List Nat)
  rules : List Rule
  periodic : List (List Nat)
  boundaries : List Boundary
  deriving Repr

end Shield.Air
