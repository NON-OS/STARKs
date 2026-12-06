# Transfer at the T1 set, pinned proof

The example transfer (`air8::shield::fixture`) proved at rate 2^-6, 26 queries, grinds 24 (query), 20 (commit) and 20 (DEEP), final degree 2^6, binary trees, from the entropy `t1 transfer`; 25-byte Keccak digests (`stark8::hash::Keccak25`), compact wire (version 2). `words.json` holds its 66 public words, `kat.txt` every challenge its transcript draws, `shape.txt` the counts its encoding depends on. Written by `t1lab`'s `emit_t1_transfer`.

Soundness: 101.708 summed bits (Johnson radius, BCIKS20), every grind one nonce and credited in full, proved in Lean with no axioms: `Shield.T1.t1_summed_bits` (`lean/Shield/T1.lean`).

| bytes | keccak256 |
|---|---|
| 58660 | `cc67a0ee7cbc770bb1f0b9ee3fb31ab78e96986068ed97ef46800703a83b1ccc` |
