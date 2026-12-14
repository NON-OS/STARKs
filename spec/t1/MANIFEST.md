# Transfer at the T1 set, pinned proof

The example transfer (`air8::shield::fixture`) proved at rate 2^-7, 23 queries, grinds 20 (query), 20 (commit) and 20 (DEEP), final degree 2^6, binary trees, from the entropy `t1 transfer`; 25-byte Keccak digests (`stark8::hash::Keccak25`), compact wire (version 2); DEEP draws a coefficient for every column at z and another at gz. `words.json` holds its 80 public words, `kat.txt` every challenge its transcript draws, `shape.txt` the set and the counts its encoding depends on. Written by `emit_t1_transfer` of `t1lab`.

Soundness: 100.24 summed bits (Johnson radius, BCIKS20), every grind one nonce and credited in full, proved in Lean with no axioms: `Shield.T1.t1_summed_bits` (`lean/Shield/T1.lean`), between 2^-100.3 and 2^-100.2.

| bytes | keccak256 |
|---|---|
| 51826 | `16f0ab0fde41d8a5a505ca7550bf1cbc071c50a948afcfca90e0db69fe1808da` |
