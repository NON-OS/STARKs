-- NONOS Operating System (AGPL-3.0-or-later)

/-!
# The position bound of a transfer input

`air8/src/shield/values.rs` `bounds`: input i of a transfer at subtree n must
sit below 8n + 4, so it may spend a queue leaf its own insert places (leaves
8n .. 8n + 3) but never one of its outputs. The AIR range-checks
gap = 8n + 3 - pos, taken in F_p, below 2^61 (a 64-row segment whose first
three bits are zero). The position is 26 bits of its path, and n is the 23
bits of the insert path (`insert.rs`, the accumulator equals word N), so
8n + 3 < 2^26 + 3. Then the gap is below 2^61 exactly when pos <= 8n + 3: a
position past it makes the gap, reduced in F_p, about p, far above 2^61.
-/

namespace Shield.PositionBound

/-- The Goldilocks prime. -/
def p : Int := 18446744069414584321

/-- The gap the AIR range-checks, as an element of F_p in [0, p). -/
def gap (n pos : Nat) : Int := ((8 * n + 3 : Int) - pos) % p

/-- The range check accepts exactly the positions below 8n + 4. -/
theorem the_gap_fits_iff_below (n pos : Nat) (hn : n < 8388608) (hpos : pos < 67108864) :
    gap n pos < 2305843009213693952 ↔ pos < 8 * n + 4 := by
  unfold gap p
  omega

/-- The leaves the transfer inserts from the queue, 8n .. 8n + 3, pass. -/
theorem a_queue_leaf_of_its_own_insert_passes (n j : Nat) (hn : n < 8388608) (hj : j < 4) :
    gap n (8 * n + j) < 2305843009213693952 :=
  (the_gap_fits_iff_below n (8 * n + j) hn (by omega)).2 (by omega)

/-- Its own outputs, 8n + 4 .. 8n + 7, do not. -/
theorem an_output_of_its_own_insert_fails (n j : Nat) (hn : n < 8388608) (hj : 4 ≤ j) (hj' : j < 8) :
    ¬ gap n (8 * n + j) < 2305843009213693952 := fun h =>
  absurd ((the_gap_fits_iff_below n (8 * n + j) hn (by omega)).1 h) (by omega)

end Shield.PositionBound
