# spec

Pinned vectors. Every directory is written by an emitter and checked by CI against a fresh run;
each `MANIFEST.md` gives the sizes and hashes of its files.

| directory | content |
|---|---|
| `format8/` | the format 8 parameter set and its caps |
| `t2/` | the T2 transfer proof (the set of the pool), words, known answers, shape and manifest |
| `t1/`, `t1-user/` | the T1 transfer proof and a user transfer, words, known answers and shape |
| `transfer8/`, `attest8/`, `evm8/` | format 8 transfer, attestation and on-chain measurement proofs |
| `poseidon2/`, `shield/`, `wallet-vectors*/`, `shield-*.json` | hash, tree, key and wallet vectors |
| `attest/`, `transfer/`, `claim/`, `activity/`, `not-before/`, `d9/` | format 7 pinned proofs |
