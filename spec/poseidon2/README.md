# Poseidon2, width 8, over Goldilocks

Plonky3's Goldilocks instance: x^7, an initial external linear layer, four
external rounds, 22 internal rounds, four external rounds (`stark8/src/poseidon2`,
checked equal to Plonky3 0.8.0 on 203 states).

| file | content |
|---|---|
| `constants.txt` | the round constants (`ext0`, `int`, `ext1`) and the internal diagonal (`diag`) |
| `vectors.json` | permutations, compressions, and the empty tree's node at every height to 32 |

The pool's tree: binary over 4-lane digests, `node(l, r)` the first four
lanes of `perm(l ‖ r)`, the zero leaf `[0, 0, 0, 0]`, and `zeros[l + 1] =
node(zeros[l], zeros[l])`. EMPTY_ROOT, the empty tree of height 32, is
`empty_root_height_32` in `vectors.json`. Lanes are canonical field elements,
below p.

`air8`'s `emit_poseidon2` writes both files and a test holds them to the
engine; `ref/poseidon2.py` is a second implementation checked against them in
CI.
