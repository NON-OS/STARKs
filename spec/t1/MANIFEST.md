# Transfer at the T1 set, pinned proof

The example transfer (`air8::shield::fixture`) proved at rate 2^-6, 25 queries, grinds 26 (query), 20 (commit) and 20 (DEEP), final degree 2^6, binary trees, from the entropy `t1 transfer`; 25-byte Keccak digests (`stark8::hash::Keccak25`), compact wire (version 2). `words.json` holds its 66 public words, `kat.txt` every challenge its transcript draws, `shape.txt` the set and the counts its encoding depends on. Written by `t1lab`'s `emit_t1_transfer`.

Soundness: 100.72 summed bits (Johnson radius, BCIKS20), every grind one nonce and credited in full, proved in Lean with no axioms: `Shield.T1.t1_summed_bits` (`lean/Shield/T1.lean`), between 2^-100.8 and 2^-100.7.

| bytes | keccak256 |
|---|---|
| 56613 | `95f02bcd36ef294fda9d1fc89cacb237082e52afe435c8ccaf93d50b5f9781fd` |
