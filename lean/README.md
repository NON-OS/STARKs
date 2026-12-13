# lean

The machine-checked core, Lean 4 (`lean-toolchain`), core only. Every figure a document quotes is a
theorem decided here, and `Shield/Audit.lean` prints the axioms of each headline theorem. Every
proof is complete, decided by the kernel and free of new axioms; CI refuses any file that is not.

Soundness: `Shield.T2` (the T2 set: 141.4 summed bits and a hash as wide as its rounds, 280 bits),
`Shield.T1` (the T1 set: 100.24 summed bits, every grind credited at what a re-drawing
prover pays, and DEEP with its extra challenge), `Shield.Launch` and `Shield.Outsourced` (the points
of format 7), `Shield.RoundByRound` and `Shield.Gaps2025`. The rest states the encodings of the
circuits, wiring and cost.

    cd lean && lake build
