-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.Layout
import Shield.Stop

/-! The first sections of `Shield.Radix`, which imports this file: layers and final at the shippedFour point; general facts. -/

namespace Shield.Radix

open Shield.Layout

/-- The shippedFour point at another fold. -/
def atFold (p : Params) (f : Nat) : Params := { p with foldLog := f }

theorem at_fold_two_is_shipped : atFold shippedFour 2 = shippedFour := by decide

theorem at_fold_keeps_the_bound (p : Params) (f : Nat) : logBound (atFold p f) = logBound p := rfl

theorem at_fold_keeps_the_domain (p : Params) (f : Nat) :
    logDomain (atFold p f) = logDomain p := rfl

theorem at_fold_keeps_the_stop (p : Params) (f : Nat) : (atFold p f).stopLog = p.stopLog := rfl

/-! ## Layers and final at the shippedFour point -/

theorem layers_by_fold :
    layers (atFold shippedFour 1) = 13 ∧ layers (atFold shippedFour 2) = 6 ∧
    layers (atFold shippedFour 3) = 4 := by decide

theorem finals_by_fold :
    finalLog (atFold shippedFour 1) = 8 ∧ finalLog (atFold shippedFour 2) = 9 ∧
    finalLog (atFold shippedFour 3) = 9 := by decide

/-- Halvings taken by the layers: layers times fold. -/
def halvings (p : Params) : Nat := layers p * p.foldLog

theorem halvings_by_fold :
    halvings (atFold shippedFour 1) = 13 ∧ halvings (atFold shippedFour 2) = 12 ∧
    halvings (atFold shippedFour 3) = 12 := by decide

/-- Radix two meets the stop exactly; radix four and eight leave one halving to the final. -/
theorem only_radix_two_meets_the_stop :
    finalLog (atFold shippedFour 1) = shippedFour.stopLog ∧
    finalLog (atFold shippedFour 2) = shippedFour.stopLog + 1 ∧
    finalLog (atFold shippedFour 3) = shippedFour.stopLog + 1 := by decide

theorem finals_in_coefficients :
    2 ^ finalLog (atFold shippedFour 1) = 256 ∧ 2 ^ finalLog (atFold shippedFour 2) = 512 ∧
    2 ^ finalLog (atFold shippedFour 3) = 512 := by decide

/-! ## General facts -/

/-- At radix two the layer count is the halvings the stop leaves. -/
theorem radix_two_layers (p : Params) (h : 1 ≤ logBound p - p.stopLog) :
    layers (atFold p 1) = logBound p - p.stopLog := by
  have e : layers (atFold p 1) = max 1 ((logBound p - p.stopLog) / 1) := rfl
  have h1 : 1 ≤ (logBound p - p.stopLog) / 1 := by omega
  rw [e, Nat.max_eq_right h1]
  omega

/-- Radix four never takes more halvings than radix two. -/
theorem radix_four_takes_no_more_halvings (p : Params) (h : 2 ≤ logBound p - p.stopLog) :
    layers (atFold p 2) * 2 ≤ layers (atFold p 1) * 1 := by
  have e2 : layers (atFold p 2) = max 1 ((logBound p - p.stopLog) / 2) := rfl
  have e1 : layers (atFold p 1) = max 1 ((logBound p - p.stopLog) / 1) := rfl
  have h2 : 1 ≤ (logBound p - p.stopLog) / 2 := by omega
  have h1 : 1 ≤ (logBound p - p.stopLog) / 1 := by omega
  rw [e2, e1, Nat.max_eq_right h2, Nat.max_eq_right h1]
  omega

/-- With one halving left the inequality fails: radix four still folds once, taking two. -/
theorem one_halving_left_breaks_it :
    layers (atFold { shippedFour with stopLog := 20 } 2) * 2 = 2 ∧
    layers (atFold { shippedFour with stopLog := 20 } 1) * 1 = 1 := by decide

/-- Radix four is short by at most one halving. -/
theorem radix_four_is_short_by_at_most_one (p : Params) (h : 2 ≤ logBound p - p.stopLog) :
    layers (atFold p 1) * 1 ≤ layers (atFold p 2) * 2 + 1 := by
  have e2 : layers (atFold p 2) = max 1 ((logBound p - p.stopLog) / 2) := rfl
  have e1 : layers (atFold p 1) = max 1 ((logBound p - p.stopLog) / 1) := rfl
  have h2 : 1 ≤ (logBound p - p.stopLog) / 2 := by omega
  have h1 : 1 ≤ (logBound p - p.stopLog) / 1 := by omega
  rw [e2, e1, Nat.max_eq_right h2, Nat.max_eq_right h1]
  omega

/-- At any fold the layers and the final together take the whole bound. -/
theorem halvings_and_final_are_the_bound (p : Params) (f : Nat) (h : f ≤ logBound p) :
    layers (atFold p f) * f + finalLog (atFold p f) = logBound p :=
  Shield.Stop.the_final_is_what_is_left (atFold p f) h

theorem layers_take_their_share_at_any_fold (p : Params) (f : Nat) (h : f ≤ logBound p) :
    layers (atFold p f) * f ≤ logBound p :=
  Shield.Stop.layers_take_their_share (atFold p f) h

/-- Folding cannot change the layer count's floor of one. -/
theorem at_least_one_layer_at_any_fold (p : Params) (f : Nat) : 1 ≤ layers (atFold p f) :=
  Shield.Stop.at_least_one_layer (atFold p f)

end Shield.Radix
