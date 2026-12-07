# Transfer at the T1 set, pinned proof

The example transfer (`air8::shield::fixture`) proved at rate 2^-6, 27 queries, grinds 20 (query), 20 (commit) and 20 (DEEP), final degree 2^6, binary trees, from the entropy `t1 transfer`; 25-byte Keccak digests (`stark8::hash::Keccak25`), compact wire (version 2). `words.json` holds its 80 public words, `kat.txt` every challenge its transcript draws, `shape.txt` the set and the counts its encoding depends on. Written by `t1lab`'s `emit_t1_transfer`.

Soundness: 100.69 summed bits (Johnson radius, BCIKS20), every grind one nonce and credited in full, proved in Lean with no axioms: `Shield.T1.t1_summed_bits` (`lean/Shield/T1.lean`), between 2^-100.7 and 2^-100.6.

| bytes | keccak256 |
|---|---|
| 61282 | `878a37616c211eeaf6e51bad0de6283e6899342c6f0b55f679d193c8947bfe71` |
