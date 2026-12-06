-- NONOS Operating System (AGPL-3.0-or-later)


/-! The first sections of `Shield.Layout`, which imports this file: . -/

namespace Shield.Layout

/-- The parameters the layout depends on. -/
structure Params where
  queries : Nat
  extraBlowup : Nat
  foldLog : Nat
  stopLog : Nat
  digest : Nat
  width : Nat
  periodic : Nat
  logTrace : Nat
  degreeLog : Nat
  window : Nat
  /-- The wire format. 5 reads the DEEP value from FRI's own layer-zero opening at FRI's
  positions and carries no DEEP root; 4 opened it in FRI layer zero at positions of its own;
  3 had a tree of its own. -/
  format : Nat := 5
  deriving DecidableEq

/-- The shipped settlement point. The constraint degree is 8, so `degreeLog` is 3. -/
def shipped : Params :=
  { queries := 12, extraBlowup := 7, foldLog := 2, stopLog := 8, digest := 24,
    width := 41, periodic := 119, logTrace := 18, degreeLog := 3, window := 2 }

/-- The composition's degree bound, as a log: the trace length times the degree. -/
def logBound (p : Params) : Nat := p.logTrace + p.degreeLog

/-- The evaluation domain: the bound, doubled, then blown up. -/
def logDomain (p : Params) : Nat := logBound p + 1 + p.extraBlowup

/-- FRI layers: the halvings the stop leaves, taken `foldLog` at a time, at least one. -/
def layers (p : Params) : Nat := max 1 ((logBound p - p.stopLog) / p.foldLog)

/-- What the layers leave for the final polynomial, as a log of its coefficient count. -/
def finalLog (p : Params) : Nat := logBound p - layers p * p.foldLog

/-- Every tree that is not a FRI layer commits one leaf per point: depth `LN`. -/
def treeDepth (p : Params) : Nat := logDomain p

/-- A radix `2^f` layer puts `2^f` values under a leaf, so layer `m` is `LN - f(m+1)` deep. -/
def friDepth (p : Params) (m : Nat) : Nat := logDomain p - p.foldLog * (m + 1)

/-- A path is a four-byte count and `depth` digests. -/
def pathBytes (p : Params) (depth : Nat) : Nat := 4 + p.digest * depth

/-- One FRI layer inside a query: the `2^f` values at sixteen bytes each, and its path. -/
def layerBytes (p : Params) (m : Nat) : Nat := 16 * 2 ^ p.foldLog + pathBytes p (friDepth p m)

/-- The layers of one query, summed. -/
def layersBytes (p : Params) : Nat → Nat
  | 0 => 0
  | n + 1 => layersBytes p n + layerBytes p n

def ood (p : Params) : Nat := p.width * p.window

/-- The roots the head carries after the region width: trace, composition, and before format 5
the DEEP root, which is FRI's first and is not repeated at 5. -/
def headRoots (p : Params) : Nat := if p.format ≤ 4 then 3 else 2

/-- The head: permutation root, region width, the roots, the frame, the FRI roots and the
final polynomial, each list behind a four-byte count. -/
def head (p : Params) : Nat :=
  p.digest + 4 + headRoots p * p.digest + 4 + 16 * ood p + 4 + p.digest * layers p + 4 +
    16 * 2 ^ finalLog p

def friStride (p : Params) : Nat := 4 + layersBytes p (layers p)

/-- The DEEP opening inside a consistency query. Format 5 carries none: the check runs at FRI's
positions and reads FRI's own layer-zero opening. Format 4 opened it in FRI layer zero, where a
leaf holds `2^f` values and the tree is `f` levels shallower than the domain; format 3 opened
one value under a tree of its own, which FRI never tested. -/
def deepOpening (p : Params) : Nat :=
  if p.format ≤ 3 then 16 + pathBytes p (treeDepth p)
  else if p.format ≤ 4 then 16 * 2 ^ p.foldLog + pathBytes p (logDomain p - p.foldLog)
  else 0

/-- A consistency opening: the DEEP opening, the trace row behind its count, the trace path,
the composition value and path. -/
def consStride (p : Params) : Nat :=
  deepOpening p + 4 + 8 * p.width + pathBytes p (treeDepth p) + 16 + pathBytes p (treeDepth p)

def sidecarStride (p : Params) : Nat := 8 * p.periodic + pathBytes p (treeDepth p)

def permStride (p : Params) : Nat := pathBytes p (treeDepth p)

/-! Section bases, each defined as the end of the one before. -/

def friBase (p : Params) : Nat := head p
def friEnd (p : Params) : Nat := friBase p + 4 + p.queries * friStride p
/-- The eight-byte grind nonce sits between the FRI queries and the consistency section. -/
def consBase (p : Params) : Nat := friEnd p + 8
def consEnd (p : Params) : Nat := consBase p + 4 + p.queries * consStride p
def sidecarBase (p : Params) : Nat := consEnd p
def sidecarEnd (p : Params) : Nat := sidecarBase p + 4 + 16 * p.periodic + p.queries * sidecarStride p
def permBase (p : Params) : Nat := sidecarEnd p
def total (p : Params) : Nat := permBase p + p.queries * permStride p

end Shield.Layout
