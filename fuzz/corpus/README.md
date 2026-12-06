# Seed corpora

`cargo fuzz run <target>` starts from `corpus/<target>`. The seeds put every
format 8 target past its length checks from the first run:

| target | seeds |
|---|---|
| `decode8` | the pinned kernel proof (`spec/attest8/kernel`), a bare header |
| `decode8c` | the same proof in the compact encoding, a bare header |
| `mutate8` | one byte flip in each part of the proof: magic, version, both roots, the claims at z, every nonce, an FRI root, the last layer, a salt, a row, a path digest, the last byte |

The flips' offsets are those of the attestation shape (13 columns, 10
chunks, 2 folds, a last layer of 8), as the reference decoder (`ref/wire.py`)
reads it.
