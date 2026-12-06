-- NONOS Operating System (AGPL-3.0-or-later)


/-! The first sections of `Shield.Activity`, which imports this file: . -/

namespace Shield.Activity

def p : Nat := 18446744069414584321

def slots : Nat := 4
def depth : Nat := 16
def rounds : Nat := 32
def words : Nat := 18
def lambda : Nat := 0
def week : Nat := 4
def count : Nat := 5
def tag : Nat := 6
def payout : Nat := 10
def key : Nat := 14
def activityDomain : Nat := 5642825895444239921
def keyDomain : Nat := 5642825895444237105
def gapBits : Nat := 16
def logTrace : Nat := 13

/-- Compressions per slot: `nk | cm`, `t | position`, then Λ_e's levels. -/
def compressions : Nat := 2 + depth
def positionRow : Nat := rounds
def checkpointRow : Nat := compressions * rounds
/-- The direction column of a chain: the column after the eight state lanes. -/
def dirCol : Nat := 8

/-- The row carrying level `m`'s direction. -/
def dirRow (m : Nat) : Nat := m * rounds - 1

/-- `(row, column)`: a slot chain's constant pins, all zero. -/
def pins : List (Nat × Nat) := [(31, 8), (32, 5), (32, 6), (32, 7)]

/-- The rows of Λ_e's sixteen directions, levels 2 to 17. -/
def lambdaDirRows : List Nat := (List.range depth).map fun k => dirRow (k + 2)

/-- The count region's columns. -/
def colLive : Nat := 0
def colPos : Nat := 4
def colGap : Nat := 8
def colK : Nat := 11
def colWalked : Nat := 12
def colRoot : Nat := 28
def countWidth : Nat := 32

/-- Rows of each region, in stack order: four chains, four index scalars, the
count, the gaps' range, the tag chain, the key chain, the statement, padding. -/
def regionRows : List Nat :=
  [608, 608, 608, 608, 32, 32, 32, 32, 2, 49, 64, 64, 32, 4096]

def distinct : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

theorem the_checkpoint_row_is_576 : checkpointRow = 576 := rfl

theorem the_pins_are_level_one's_direction_and_the_position_word's_lanes :
    pins = [(dirRow 1, dirCol), (positionRow, 5), (positionRow, 6), (positionRow, 7)] := rfl

/-- Λ_e's directions are sixteen different rows, none a pinned row, all
before the checkpoint. -/
theorem lambda's_directions_are_their_own_rows :
    distinct lambdaDirRows = true ∧
    lambdaDirRows.all (fun r => !(pins.map (·.1)).contains r) = true ∧
    lambdaDirRows.all (· < checkpointRow) = true := by decide

/-- The last direction is level 17's, the chain's last compression. -/
theorem the_walk_ends_at_the_checkpoint :
    lambdaDirRows.getLast? = some (checkpointRow - 1 - rounds) ∧
    compressions = depth + 2 := ⟨rfl, rfl⟩

end Shield.Activity
