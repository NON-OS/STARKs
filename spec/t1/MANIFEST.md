# Transfer at the T1 set, pinned proof

The example transfer (`air8::shield::fixture`) proved at rate 2^-6, 25 queries, grinds 26 (query), 20 (commit) and 20 (DEEP), final degree 2^6, binary trees, from the entropy `t1 transfer`; 25-byte Keccak digests (`stark8::hash::Keccak25`), compact wire (version 2). `words.json` holds its 80 public words, `kat.txt` every challenge its transcript draws, `shape.txt` the set and the counts its encoding depends on. Written by `t1lab`'s `emit_t1_transfer`.

Soundness: 100.72 summed bits (Johnson radius, BCIKS20), every grind one nonce and credited in full, proved in Lean with no axioms: `Shield.T1.t1_summed_bits` (`lean/Shield/T1.lean`), between 2^-100.8 and 2^-100.7.

| bytes | keccak256 |
|---|---|
| 55863 | `732677efd5d477ae08d4d0c1b38f1c3b23d4e87087292f29874d3b553d2c8337` |
