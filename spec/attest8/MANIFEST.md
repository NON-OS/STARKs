# Format 8 attestation pinned proofs

The kernel, capsule and bootloader slots of format 7's fixture tree, at the format 8 set (`spec/format8/params.txt`), from the entropy `fixture <slot>`. Their public words equal format 7's for the same slots.

| slot | kind | index | bytes | keccak256 |
|---|---|---|---|---|
| kernel | 0 | 3 | 112677 | `526f84e07061a99ee38b90e6888c1c923ef9efd367dad4ed4143f054432ee4a0` |
| capsule | 1 | 77 | 112677 | `498df14cdc983e7360cf46a95a962196c935a62a2cbaec4f3e7b677e273d44a5` |
| bootloader | 3 | 200 | 112677 | `dd5d6cc2b0ab48f5eb6c0e0cd794c946e7e58c43a555318fc68874df1ae9a4ba` |

Beside each proof, `kat.txt` lists every challenge its transcript draws, in order: α, z, the DEEP coefficients γ, the folding challenges β and the query positions. `poseidon.txt` holds the attestation AIR's matrix and round constants. Tests hold both files to the engine, and the reference verifier (`ref/`) must reproduce both.
