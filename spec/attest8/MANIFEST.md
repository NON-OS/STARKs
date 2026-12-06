# Format 8 attestation pinned proofs

The kernel, capsule and bootloader slots of format 7's fixture tree, at the format 8 set (`spec/format8/params.txt`), from the entropy `fixture <slot>`. Their public words equal format 7's for the same slots.

| slot | kind | index | bytes | keccak256 |
|---|---|---|---|---|
| kernel | 0 | 3 | 112677 | `1117ae613050dacc1fca2bdb10363d5fa170c8a511c059a085d8a317f0060319` |
| capsule | 1 | 77 | 112677 | `6321c437113e3ce383e00b62a617be37d9060f33794b816e5f55e3645a487d86` |
| bootloader | 3 | 200 | 112677 | `d8d05c4292ef3cc9c41e55b65f65c2c17cee53573a633cc32a7af8e85f992279` |

Beside each proof, `kat.txt` lists every challenge its transcript draws, in order: α, z, the DEEP coefficients γ, the folding challenges β and the query positions. `poseidon.txt` holds the attestation AIR's matrix and round constants. Tests hold both files to the engine, and the reference verifier (`ref/`) must reproduce both.
