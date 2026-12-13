# Transfer at the T2 set, pinned proof

The example transfer (`air8::shield::fixture`) proved at rate 2^-9, 27 queries, grinds 24 (query), 24 (commit) and 24 (DEEP), final degree 2^8, binary trees, from the entropy `t2 transfer`; 35-byte digests and transcript of two Keccak-256 calls each (`stark8::hash::Keccak35`), compact wire (version 2). `words.json` holds its 80 public words, `kat.txt` every challenge its transcript draws, `shape.txt` the set and the counts its encoding depends on. Written by `emit_t2_transfer` of `t1lab`.

Soundness: 141.4 summed bits (Johnson radius, BCIKS20, proximity m = 5), every grind one nonce and credited in full, and 280-bit digests and transcript state, so a collision costs about 2^140 Keccak calls; the sum is proved in Lean with no axioms (`lean/Shield/T2.lean`).

| bytes | keccak256 |
|---|---|
| 70116 | `41dc7685315d7e0c89dd6721c3ae040fbafc475656725625841f77886f2fdf81` |
