-- NONOS Operating System (AGPL-3.0-or-later)

/-!
The transfer AIR as data. An `E` is an expression over a two-row window:
field constants, the symbolic public words and token flag, cells of the
current and next row, cells of the periodic table at the current row, and
their sums, differences and products. The row rules use the window alone; the
transition constraints also read the periodic cells (`E.per`). A `Rule` is one
expression and the index of the row set it vanishes on. A `Circuit` is the
shape, the row rules, the transition constraints, the periodic columns and the
boundary. `Shield/Air/Generated.lean` holds the one value, emitted from air8
and diffed by tools/check.sh, so the Lean proofs reason about the circuit the
prover and verifiers use, not a copy of it.

The row rules come from `air8::shield::expr::E`; the transition constraints
come from running `air8::shield::air::transitions` over a symbolic field
(`t1lab::sym`), so `transitionExprs` is the exact expression the prover
evaluates on every transition row, the Poseidon2 lane steps among them.
-/

namespace Shield.Air

/-- An expression over the current row, the next row and the periodic table. -/
inductive E where
  | const (v : Nat)
  | word (i : Nat)
  | flag
  | cur (c : Nat)
  | next (c : Nat)
  | per (c : Nat)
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

/-- The transfer AIR: its shape, row rules, transition constraints (each
vanishes on every transition row, between the current row and the next),
periodic columns and boundary. `transitions` is the count, and the length of
`transitionExprs`. -/
structure Circuit where
  columns : Nat
  logRows : Nat
  transitions : Nat
  words : Nat
  rowSets : List (List Nat)
  rules : List Rule
  transitionExprs : List E
  periodic : List (List Nat)
  boundaries : List Boundary
  deriving Repr

end Shield.Air
