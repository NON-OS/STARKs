# 4. Zero knowledge

A proof reveals values and digests; both are masked (`stark8/src/stark/zk.rs`, `salt.rs`). The
randomness is a Keccak stream from the prover's entropy, under separate domain tags for the masks
(`NONOS-STARK8-ZK`) and the salts (`NONOS-STARK8-SALT`).

## 4.1 Values

- **Trace.** Each column is revealed at the q query points, at the q points after them through the
  composition, and at z and gz: 2q + 2 points off the trace domain. The last 2q + 2 rows of every
  column are uniform and no transition reads them; the map from those rows to the revealed values
  is a scaled Cauchy matrix, invertible, so the values are uniform. A statement has
  n - 2q - 3 rows: at T1 (2^11 rows, 23 queries), 1,999 of 2,048, of which the transfer
  uses 1,984 (62 blocks of 32).
- **Composition.** H is cut at stride s = n - (q + 1); chunk j carries `x^s ρ_j - ρ_(j-1)` with ρ
  uniform of degree at most q. The masks cancel in `Σ_j x^(js) H'_j = H`, every chunk stays below
  degree n, and the q + 1 values a chunk reveals are uniform but for the one sum the verifier
  checks.
- **FRI.** A uniform G of degree below n is committed beside the chunks and added to the DEEP
  polynomial, so every FRI opening is an opening of a uniform polynomial of degree below n.

## 4.2 Digests

An authentication path reveals digests of leaves the proof does not open. Unsalted, a guessed
witness would fix the random rows and let those digests be recomputed offline. So every leaf of
every tree (trace, composition, each FRI layer) is `H(s0 ‖ s1 ‖ row)` with (s0, s1) uniform in
F_p^2, fresh a leaf and opened with it. In the random-oracle model an unopened salted leaf is a
uniform digest, independent of its row. The salts cost 16 bytes an opening.

## 4.3 Simulator

Draw every revealed value uniformly subject to the verifier's identities, build FRI honestly from a
polynomial chosen to match, draw each unopened leaf digest uniformly, and program the oracle at the
opened leaves. `stark8/tests/stark.rs` checks that two proofs of one statement share no digest,
and `stark8/tests/zk.rs` that the masked chunks sum to H and fit below n.

## 4.4 The entropy

The prover takes its entropy from the caller. The masks' and salts' streams are Keccak in counter
mode over a seed hashed from it; a caller may pass fresh randomness or the output of a PRF keyed
by a secret it alone holds. With a PRF, the proof stays zero knowledge up to the PRF's advantage
while the key is secret, provided the PRF's input covers the whole statement and witness (two
witnesses must never share a mask); equal inputs then give identical proofs, revealing only their
equality, and the key's disclosure unmasks every proof made under it.
