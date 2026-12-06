# The note scheme's hashes

Proposed layouts for the transfer statement ([docs/24](../../docs/24-transfer-air.md), section 1),
to be confirmed against the wallet before the transfer AIR is pinned. Every hash is a tagged
Poseidon2 sponge (`spec/poseidon2`): lane 6 the tag, lane 7 the input length, lanes 0..3
overwritten by each chunk of four and a permutation after each, the output lanes 0..3.

| value | inputs | tag |
|---|---|---:|
| cm | pk, v, asset (five 32-bit limbs, low first), rho | 1 |
| nf | nk, cm, pos | 2 |
| nf of a dummy | seed, then five zeros (nf's length) | 3 |
| nk | sk | 4 |
| pk | nk | 5 |

`vectors.json` holds notes (sk, v, asset, rho, pos and the nk, pk, cm and nf they give) and dummy
nullifiers. `air8`'s `emit_shield` writes it and a test holds it to `air8::shield::hash`;
`ref/shield.py` is a second implementation checked against it in CI.
