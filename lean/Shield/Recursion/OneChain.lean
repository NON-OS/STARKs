-- NONOS Operating System (AGPL-3.0-or-later)


/-! The first sections of `Shield.Recursion`, which imports this file: one chain; the measured point; per query and per proof. -/

namespace Shield.Recursion

/-! ## One chain -/

/-- A chain over a row of `values` field elements into a tree of `depth` levels. -/
def chainRows (values depth : Nat) : Nat := (values / 4 + depth) * 32

/-- The tree walk alone: one 32-round compression per level. -/
def walkRows (depth : Nat) : Nat := depth * 32

/-- The leaf absorption alone. -/
def leafRows (values : Nat) : Nat := values / 4 * 32

/-- The outer's tree depth. -/
def outerDepth : Nat := 25

theorem chain_is_leaf_plus_walk (v d : Nat) : chainRows v d = v / 4 * 32 + walkRows d := by
  unfold chainRows walkRows
  exact Nat.add_mul _ _ _

theorem chain_splits (v d : Nat) : chainRows v d = leafRows v + walkRows d := by
  unfold leafRows
  exact chain_is_leaf_plus_walk v d

/-- The walk does not depend on the width. -/
theorem the_walk_ignores_the_width (v d : Nat) : chainRows v d - v / 4 * 32 = walkRows d := by
  rw [chain_is_leaf_plus_walk]
  omega

theorem the_walk_is_a_floor (v d : Nat) : walkRows d ≤ chainRows v d := by
  rw [chain_is_leaf_plus_walk]
  omega

theorem walk_adds (a b : Nat) : walkRows (a + b) = walkRows a + walkRows b := by
  unfold walkRows
  exact Nat.add_mul _ _ _

theorem walk_closed (d : Nat) : walkRows d = 32 * d := by
  unfold walkRows
  exact Nat.mul_comm _ _

/-- Values under four absorb in the walk's first compression and cost nothing extra. -/
theorem a_narrow_row_is_free (v d : Nat) (h : v < 4) : chainRows v d = walkRows d := by
  rw [chain_is_leaf_plus_walk]
  omega

/-- Width only enters through `v / 4`, so rows that agree there cost the same. -/
theorem chain_depends_on_quarters (v w d : Nat) (h : v / 4 = w / 4) :
    chainRows v d = chainRows w d := by
  unfold chainRows
  rw [h]

/-! ## The measured point -/

theorem outer_trace_chain : chainRows 41 outerDepth = 1120 := by decide

theorem outer_trace_chain_expanded : (41 / 4 + 25) * 32 = (10 + 25) * 32 := by decide

theorem outer_walk : walkRows outerDepth = 800 := by decide

theorem outer_leaf : leafRows 41 = 320 := by decide

theorem outer_leaf_plus_walk : leafRows 41 + walkRows outerDepth = 1120 := by decide

/-- The walk is most of the chain at 41 columns. -/
theorem the_walk_dominates_at_41 : 2 * leafRows 41 < walkRows outerDepth := by decide

/-! ## Per query and per proof -/

/-- Four chains a query, each at least the walk. -/
def floorPerQuery (d : Nat) : Nat := 4 * walkRows d

def queries : Nat := 16

def floorPerProof (d : Nat) : Nat := queries * floorPerQuery d

/-- The row ceiling the outer circuit is sized to. -/
def rowCap : Nat := 131072

theorem row_cap_is_two_to_the_seventeen : rowCap = 2 ^ 17 := by decide

theorem floor_per_query_closed (d : Nat) : floorPerQuery d = 128 * d := by
  unfold floorPerQuery walkRows
  omega

theorem floor_per_proof_closed (d : Nat) : floorPerProof d = 2048 * d := by
  unfold floorPerProof queries floorPerQuery walkRows
  omega

theorem outer_floor_per_query : floorPerQuery outerDepth = 3200 := by decide

theorem outer_floor_per_proof : floorPerProof outerDepth = 51200 := by decide

theorem outer_floor_fits : floorPerProof outerDepth < rowCap := by decide

theorem outer_floor_headroom : rowCap - floorPerProof outerDepth = 79872 := by decide

/-- The floor alone would reach the cap at depth 64. -/
theorem the_floor_reaches_the_cap : floorPerProof 64 = rowCap := by decide

/-- The full four chains at 41 columns, before any other verifier work. -/
theorem outer_chains_per_proof : queries * (4 * chainRows 41 outerDepth) = 71680 := by decide

end Shield.Recursion
