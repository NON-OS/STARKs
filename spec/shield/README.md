# The note scheme's hashes

The hashes of the transfer statement ([docs/02](../../docs/02-statements.md), section 2.2), for a
wallet to match byte for byte. Every hash is a tagged Poseidon2 sponge (`spec/poseidon2`): lane 6
the tag, lane 7 the input length, lanes 0..3 overwritten by each chunk of four and a permutation
after each, the output lanes 0..3.

| value | inputs | tag |
|---|---|---:|
| cm | t, v, the asset's three limbs (56, 56, 48 bits, low first; zero for ETH) | 1 |
| nf | nk, cm, pos | 2 |
| nf of a dummy | seed, then five zeros (nf's length) | 3 |
| nk | sk | 4 |
| pk | nk | 5 |
| t, the owner tag | pk, r | 6 |

`vectors.json` holds notes (sk, r, v, the asset's limbs, pos and the nk, pk, t, cm and nf they
give) and dummy nullifiers. `air8`'s `emit_shield` writes it and a test holds it to
`air8::shield::hash`; `ref/shield.py` is a second implementation checked against it in CI.
