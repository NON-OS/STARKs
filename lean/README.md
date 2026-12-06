# lean

The machine-checked core, Lean 4 (`lean-toolchain`), core only. Every figure a document quotes is a
theorem decided here, and `Shield/Audit.lean` prints each headline theorem's axioms. Every proof is
complete, decided by the kernel and free of new axioms; CI refuses any file that is not.

Soundness: `Shield.T1` (the T1 set: 101.708 summed bits, every grind credited at what a re-drawing
prover pays, and DEEP with its extra challenge), `Shield.Launch` and `Shield.Outsourced` (format 7's
points), `Shield.RoundByRound` and `Shield.Gaps2025`. The rest states the circuits' encodings,
wiring and cost.

    cd lean && lake build
