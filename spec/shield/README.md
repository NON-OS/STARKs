# The note scheme's hashes

The hashes of the transfer statement ([docs/02](../../docs/02-statements.md), section 2.2), for a
wallet to match byte for byte (`spec/poseidon2`). The owner tag and the commitment are one
truncated permutation each, `compress(l, r)`, the first four lanes of `perm(l ‖ r)`. The others
are a tagged Poseidon2 sponge: lane 6 the tag, lane 7 the input length, lanes 0..3 overwritten by
each chunk of four and a permutation after each, the output lanes 0..3.

| value | definition |
|---|---|
| t, the owner tag | `compress(pk, [r0, r1, r2, 6])`, r three lanes |
| cm | `compress(t, [v, a0, a1, a2 + 2^48])`, the asset's limbs 56, 56 and 48 bits, low first; zero for ETH |
| nf | sponge, tag 2: nk, cm, pos |
| nf of a dummy | sponge, tag 3: seed, then five zeros (nf's length) |
| nk | sponge, tag 4: sk |
| pk | sponge, tag 5: nk |

`vectors.json` holds notes (sk, r, v, the asset's limbs, pos and the nk, pk, t, cm and nf they
give) and dummy nullifiers. `air8`'s `emit_shield` writes it and a test holds it to
`air8::shield::hash`; `ref/shield.py` is a second implementation checked against it in CI.
