# 26. Path B: a KZG wrap on BLS12-381, design note

Status: design, no code. Path A, the transparent STARK verifier ([docs/25](25-t1-verifier.md)),
stays the path any machine can verify; path B wraps the same statement into a succinct proof the
pool checks with the EIP-2537 BLS12-381 precompiles. Figures marked "estimate" are not measured;
section 3 says how each will be.

## 1. The recursion chain

| layer | proof | field, hash | what it proves | size (estimate) |
|---|---|---|---|---|
| L0 | the transfer STARK | Goldilocks, Poseidon2 (width 8) Merkle and transcript | the transfer AIR, 66 public words | as T1, 2^12 rows |
| L1 | a recursive STARK | Goldilocks, Merkle by Poseidon2 over BLS12-381's scalar field | L0's verifier, as an AIR | 2^17 rows, about 100 columns |
| L2 | PLONK with KZG on BLS12-381 | BLS12-381 Fr | L1's verifier, as a circuit | 1M to 2M gates, 2^21 |

L0 is the T1 proof with its Keccak trees and transcript replaced by Poseidon2 over Goldilocks
(`stark8::hash::Poseidon2`); Keccak inside a recursive AIR costs thousands of rows a hash. L1's
AIR checks about 2,700 Poseidon2 permutations (26 queries, four trees, depth up to 18, and leaf
hashes) at about 32 rows each, plus DEEP and FRI arithmetic: about 2^17 rows. L1 commits with
Poseidon2 over Fr, its Goldilocks values packed three to a word, so L2 hashes natively; it runs
at rate 2^-8, which needs about 20 queries for 100 summed bits (Johnson radius), against 26 at
2^-6. L2 checks L1: about 1,800 Merkle permutations at about 300 gates each with an x^5 S-box,
leaf hashes, and Goldilocks arithmetic emulated in Fr with lookup range checks; the gate count is
dominated by hashing. Each count is an estimate until the L1 AIR and the L2 circuit exist.

## 2. The SRS

Ethereum's EIP-4844 ceremony gives at most 2^15 G1 powers, too few for L2. Two public BLS12-381
phase-1 ceremonies are larger:

| ceremony | size | contributions | trust |
|---|---|---|---|
| Zcash Powers of Tau (2017 to 2018) | circuits up to 2^21 | 87 | one honest contribution |
| Filecoin phase 1 (2020) | circuits up to about 130M (2^27) | public transcript | one honest contribution |

PLONK needs about n G1 powers and [tau] in G2 for an n-gate circuit. Zcash's fits only if L2
stays under 2^21 gates with room for PLONK's blinding; Filecoin's fits with margin, and its first
2^22 G1 powers are about 200 MB. The recommendation is Filecoin's, truncated: the wallet's prover
downloads the first 2^22 powers, checks them against the published transcript's hash and checks
their internal consistency by a random linear combination of pairings. The pool's verifier pins
[1] and [tau] in G2 and the circuit's verification key (its selector and permutation commitments,
made with that SRS) as immutable constants; nothing else of the SRS reaches the chain.

## 3. Prover cost

Estimate, to be measured on a prototype at each layer: L0 as T1 (about 5 s on 4 cores; Poseidon2
over Goldilocks is close to Keccak natively); L1 at 2^17 rows and rate 2^-8 in 10 s to 30 s and 1
GB to 2 GB; L2's PLONK at 2^21 gates, dominated by about ten MSMs of 2^21 points and the FFTs over
Fr, in 40 s to 120 s on 4 cores and 20 s to 60 s on 8, with 4 GB to 8 GB peak. L2 is beyond a
phone; it is a desktop-class proof made by the wallet's own machine, with no relayer. The
prototype will report each layer's time on 4 and 8 cores and its peak memory, as
`evm/measure_t1.py` does for path A.

## 4. Gas on chain (EIP-2537, Final)

| item | cost |
|---|---:|
| pairing check, 2 pairs (32,600 a pair + 37,700) | 102,900 |
| G1 MSM, about 18 points (12,000 each, discount 0.677 at 16) | about 150,000 |
| Fr arithmetic, transcript, vanishing polynomial, one inversion | about 30,000 |
| calldata: about 9 G1 points at 96 bytes, about 7 Fr scalars, the 66 words | about 40,000 |
| transaction base | 21,000 |
| **total (estimate)** | **about 350,000** |

G1 points go on the wire uncompressed (decompressing needs a square root in Fp, which costs more
than the 48 bytes save) and are padded to EIP-2537's 128-byte encoding in memory. Groth16 would
cost less, three pairings, but needs a circuit-specific ceremony, which the rules exclude.

## 5. Soundness

The composition is sound if every layer is: L0 and L1 at about 100 summed bits each (Johnson
radius, BCIKS20, provable), and L2's PLONK under KZG in the algebraic group model with the random
oracle, reducing to q-DLOG on BLS12-381 with q up to 2^22. BLS12-381 is estimated at about 117
bits against discrete logarithms in its target group, and Cheon's attack on q-type assumptions
costs about sqrt(r / q), about 2^116 here. A union bound makes the whole at about 99 bits,
classically, under those assumptions and one honest SRS contributor. That is a conjecture-based
level, not a provable one like path A's, and it is not post-quantum. Each path is reported with
its own basis; neither borrows the other's.

## 6. What changes elsewhere

- **shield-core:** the L0 variant (the Poseidon2 hash set), the L1 and L2 provers, the truncated
  SRS's download and checks; path A's prover is unchanged.
- **L1-Shield:** the pool takes either proof for the same 66 words: `verifyA(proof, words)` as
  today, or `verifyB(wrap, words)`, which binds the words as L2's public inputs (Fr-packed) and
  checks the pairing. Nullifiers and commitments are the words' own, so both paths spend the same
  notes once. Both verifier addresses are immutable; the pool has no owner, pause or operator.
- **nox_verify:** a Rust verifier for L2, so the reference can refuse what the chain refuses.

## 7. Next

Measure before building: the L1 AIR's row count from a Poseidon2-Goldilocks L0 proof, and L2's
gate count from a circuit skeleton; if L2 exceeds 2^21, Zcash's setup is out and Filecoin's is the
only fit. Path A's optimisation continues alongside.
