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
4. absorb the trace at z and gz and every chunk at z; grind; draw the DEEP coefficients, γ for each
   column (shared by z and gz), γ'' for each chunk, then δ, which weights the gz terms
   ([27-deep-delta.md](27-deep-delta.md));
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
| DEEP, two lines (γ, then δ), after 20 bits | 122.0 |
| each of 6 folds, a degree-7 curve, after 20 bits | 120.2 |
| queries, (√ρ (1 + 1/2m))^54 after 20 bits, m = 64 | 100.4 |
| **sum (Johnson radius, BCIKS20)** | **100.39** |
| capacity heuristic: not a security level, its conjecture is disproved (ePrint 2025/2046, 2026/782) | 182 |

Every admitted trace length clears 100 summed bits (Johnson radius, BCIKS20;
`stark_params/tests/format8.rs`), as the Lean statement `format8_sum_all` proves over the caps.
Query positions are the low bits of a squeezed word over a power-of-two domain, exactly uniform.

C counts every power of α: transition constraints, row constraints (a rule on a chosen set S of
rows, divided by Z_S(x) = Π_{i∈S}(x − g^i), `stark8/src/stark/rowsets.rs`) and boundaries, at most
1024 together. A row constraint's quotient is a polynomial exactly when it vanishes on S, its
degree is at most max_degree − 1 so the quotient fits the chunks, and z is drawn off the trace
domain so Z_S(z) ≠ 0. The sets and which set each constraint uses are absorbed into the
transcript. So `format8_sum_all` covers row constraints with no new term.

Zero knowledge, the wire and the measurements are in `21-format8-zk-wire.md`; the on-chain verifier
and the single-transfer floor in `22-format8-on-chain.md`.
