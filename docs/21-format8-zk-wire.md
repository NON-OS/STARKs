# Format 8: zero knowledge, wire, measurements

The protocol, parameters and soundness are in `20-format8.md`.

## 5. Zero knowledge

A proof reveals values and digests. Both are covered.

**Values.** Each trace column is revealed at the q query points, at their successors through the
composition, and at z and gz: 2q + 2 points off the trace domain. The last 2q + 2 rows are uniform
and no constraint reads them; the map from those rows to the revealed values is a scaled Cauchy
matrix, invertible, so the values are uniform. Each composition chunk is revealed at q + 1 points;
chunk j carries `x^s ρ_j − ρ_{j−1}` with ρ uniform of degree at most q, so its revealed values are
uniform but for the one sum the verifier checks. FRI opens the DEEP polynomial plus a uniform G of
degree below n, an opening of a uniform polynomial.

**Digests.** A path reveals the digests of leaves the proof does not open. Unsalted, a guessed
witness would fix the random rows and let those digests be recomputed and compared offline. So every
leaf of every tree (trace, composition, each FRI layer) is H(s0 ‖ s1 ‖ row) with (s0, s1) uniform in
F_p², fresh per leaf and opened with it (`stark8/src/stark/salt.rs`). In the random-oracle model an
unopened salted leaf is a uniform digest, independent of its row.

**Simulator.** Draw every revealed value uniformly subject to the verifier's identities, build FRI
honestly from a polynomial chosen to match, draw each unopened leaf digest uniformly, and program
the oracle at the opened leaves. The tests check that two proofs of one statement share no digest
(`stark8/tests/stark.rs`). The salts cost 16 bytes an opening: 3.2% of an attestation proof.

Random rows leave n − 2q − 3 rows for a statement: 401 of the attestation's 512.

## 6. Wire

Big-endian, every count fixed by the AIR and the parameter set (`stark8/src/wire/`). A decoder
refuses a wrong magic or version, any length but the exact one, and any element at or above p, so a
proof has one encoding.

Version 2, the compact encoding, keeps version 1's head; then per tree (trace, composition, each FRI
layer) it sends every distinct opened leaf once, ascending, and one multiproof of the tree's paths.
The positions come from replaying the head's transcript (`stark8/src/stark/replay.rs`), so every
count is known before it is read and the encoding stays canonical. Decoding rebuilds the full proof,
which the unchanged verifier checks: the compact form changes the bytes and nothing the verifier
decides. The attestation proof falls from 112,677 to about 64,200 bytes.

`fuzz/fuzz_targets/decode8.rs`, `decode8c.rs` and `mutate8.rs` drive the decoders and the verifier
from committed seeds (`fuzz/corpus`).

## 7. A second verifier

`ref/` is a verifier in Python, standard library only, written from this page rather than ported.
CI runs it against the gate's Rust check (`nox_verify::format8`) on the three pinned proofs and on
mutants of them; any difference in acceptance or refusal class fails the build. Beside each pinned
proof, `kat.txt` lists every challenge its transcript draws (α, z, each γ, each β, each position);
the engine's tests and the reference both reproduce it draw by draw.

## 8. Measured

The attestation, one slot of a 256-slot tree, on one thread:

| | format 7 | format 8 |
|---|---:|---:|
| rows | 2^14 | 2^9 |
| committed domain | 2^23 | 2^12 |
| prover time | 52 s on 4 threads | 2.0 s on 1 |
| peak memory | 1.38 GB | 13 MB |
| proof | 113.7 kB | 112.7 kB, salts included |
| verifier | | 1.5 ms |
| summed soundness | 78.3 bits | 100.39 bits |

Most of format 8's prover time is its grinds: one before the DEEP coefficients, one before each
of the attestation's two folds (its 2^12 domain at rate 2^-3 has degree 2^9, folded to 2^3), and
one before the queries, four in all.

