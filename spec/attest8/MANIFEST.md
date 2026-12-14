# Format 8 attestation pinned proofs

The kernel, capsule and bootloader slots of format 7's fixture tree, at the format 8 set (`spec/format8/params.txt`), from the entropy `fixture <slot>`. Their public words equal format 7's for the same slots.

| slot | kind | index | bytes | keccak256 |
|---|---|---|---|---|
| kernel | 0 | 3 | 112677 | `1d166f8e49f47a7b54c59d5dd5665742c1023f2dee330ce9a3e3ba6e3c499d55` |
| capsule | 1 | 77 | 112677 | `bf9483a52aa08075483464485166745ab1919816196b122679be374d2bc02644` |
| bootloader | 3 | 200 | 112677 | `296b26ac4f8e13b39ca349702459c775cc0eb9c0f1cd111fe52918ace4d9cf67` |

Beside each proof, `kat.txt` lists every challenge its transcript draws, in order: α, z, the DEEP coefficients γ, the folding challenges β and the query positions. `poseidon.txt` holds the attestation AIR's matrix and round constants. Tests hold both files to the engine, and the reference verifier (`ref/`) must reproduce both.
