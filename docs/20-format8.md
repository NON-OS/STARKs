# Format 8

Format 8 is the second proof system in this repository. It states the same statements as format 7
over the same Poseidon, and changes how they are proven: challenges in the cubic extension of
Goldilocks, a composition split into chunks so the committed domain is the trace length times the
blowup, zero knowledge by masking, and one parameter set for every use. The engine is `stark8/`
(`no_std`, no dependencies), the circuits `air8/`, the parameters `spec/format8/params.txt`.

## 1. Fields and hash

| | |
|---|---|
| base field | Goldilocks, p = 2^64 − 2^32 + 1 |
| challenge field | F_p³ = F_p[X]/(X³ − 2), about 2^192 elements; 2 is not a cube and 3 divides p − 1 |
| commitments | Keccak-256 Merkle trees, 32-byte digests; a leaf hashes a whole row |
| transcript | a Keccak-256 chain; field draws by rejection, so exactly uniform; an F_p³ draw takes three words of one squeeze |

## 2. The protocol

The transcript order, which prover and verifier both follow (`stark8/src/stark/`):

1. absorb the protocol label, the parameter set, the AIR's shape, its statement and one digest of its periodic columns;
2. commit the trace, its last 2q + 2 rows random; draw α;
3. compute the composition H on a coset domain of at least its degree, one coset of n points at a
   time; cut it at stride s = n − (q + 1) into masked chunks; commit them beside a mask G; draw z
   outside the trace and commitment domains;
4. absorb the trace at z and gz and every chunk at z; grind; draw independent DEEP coefficients;
5. run FRI at radix 8 on the DEEP polynomial plus G, a grind before each folding challenge and
   before the query draw; send the last layer as coefficients;
6. open the trace and composition rows at every query position.

The verifier checks the composition identity at z, `Σ_j z^{js} H'_j(z) = H(z)` with H(z)
recomputed from the claims, then FRI, then each query's DEEP value against FRI's first layer.

The committed domain is n · 2^b whatever the constraint degree, because the quotient is split into
chunks of degree below n. A transition of degree d costs evaluation work on a domain of about d · n
points, which is transient and streamed, and nothing more.

## 3. Parameters and caps

One set, `spec/format8/params.txt`: rate 2^-3, 54 queries, 20-bit grinds before the DEEP
coefficients, each fold and the queries, a final layer below degree 8. An AIR is admitted only within
the caps: 2^19 rows, a 2^22 domain, degree 16, 1024 constraints and boundaries together. Prover and
verifier both refuse anything beyond them (`stark8/src/stark/caps.rs`). The calculator, the verifier
and the circuits are held to the file by tests; the Lean statement and the on-chain constants are to
be checked against it at the revision that pins this repository.

## 4. Soundness

Each round's error is charged under the Johnson-radius gaps bound of BCIKS20 (`stark_params`), and
the claim is the sum of every round's error: composition, out of domain, DEEP, one term per FRI
fold, and the query phase. At the caps:

| round | bits |
|---|---:|
| composition, C/\|F\| | 182.0 |
| out of domain, d·n/\|F\| | 169.0 |
| DEEP, one line, after 20 bits | 123.0 |
| each of 6 folds, a degree-7 curve, after 20 bits | 120.2 |
| queries, (√ρ (1 + 1/2m))^54 after 20 bits, m = 64 | 100.4 |
| **sum** | **100.39** |
| conjectured | 182 |

Every admitted trace length clears 100 summed and 128 conjectured bits
(`stark_params/tests/format8.rs`). Query positions are the low bits of a squeezed word over a
power-of-two domain, exactly uniform.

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
proof has one encoding. `fuzz/fuzz_targets/decode8.rs` and `mutate8.rs` drive it.

## 7. Measured

The attestation, one slot of a 256-slot tree, on one thread:

| | format 7 | format 8 |
|---|---:|---:|
| rows | 2^14 | 2^9 |
| committed domain | 2^23 | 2^12 |
| prover time | 52 s on 4 threads | 2.7 s on 1 |
| peak memory | 1.38 GB | 13 MB |
| proof | 113.7 kB | 112.7 kB, salts included |
| verifier | | 1.5 ms |
| summed soundness | 78.3 bits | 100.39 bits |

Most of format 8's prover time is its grinds: one before the DEEP coefficients, one before each
of the attestation's two folds (its 2^12 domain at rate 2^-3 has degree 2^9, folded to 2^3), and
one before the queries, four in all.

## 8. On chain

`evm/` holds a format 8 verifier in Solidity with Yul for the query work, compiled with solc 0.8.28
and measured on titanoboa's local EVM under Prague rules; it is a pure static call (Keccak, the
modexp precompile, arithmetic). It accepts the pinned proof in `spec/evm8/attest` and refuses a moved
word, a flipped byte and a cut proof (`evm/tests`). The measurement set is
`stark_params::points::EVM8_ATTEST`: rate 2^-12, 13 queries after a 28-bit grind, four-ary Merkle
trees, 105.5 summed bits.

| step | execution gas |
|---|---:|
| the first complete verifier, Solidity throughout | 1,909,529 |
| periodic columns and each query in Yul | 1,315,208 |
| an F_p³ draw from one squeeze | 1,288,028 |
| four-ary trees, rate 2^-12, 13 queries | 1,020,774 |
| modexp powers, a straight-line fold, switch-placed levels | 858,576 |
| split into one file a concern | 866,612 |

Of the last figure about 354k is the attestation circuit at z, whose nine periodic columns and
Poseidon round a final-layer circuit designed for the EVM does not need, and about 39k is each query.
A bare four-ary Merkle level costs about 250 gas, so 13 queries' paths alone are near 130k. The
projected floor for one transfer is 400k to 450k, above the 330k a validateUserOp may spend: a
transparent verifier at 100 provable bits does not fit that budget, and settlement is designed around
it (an aggregator check once a bundle, verification in the execution phase, or the direct path).
