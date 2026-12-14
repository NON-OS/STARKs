# 1. The protocol

Format 8: a transparent STARK over Goldilocks with challenges in a cubic extension, a composition
split into masked chunks, DEEP with one shared row sum, and FRI at radix 8. The engine is
`stark8/` (`no_std`, no dependencies), the circuits `air8/`.

## 1.1 Fields and hashes

| | |
|---|---|
| base field | Goldilocks, p = 2^64 - 2^32 + 1 |
| challenge field | K = F_p^3 = F_p[X]/(X^3 - 2), about 2^192 elements; 2 is not a cube and 3 divides p - 1 |
| commitments | binary Keccak-256 Merkle trees; a leaf hashes its salts and a whole row; digests 32 bytes, 25 bytes (`stark8::hash::Keccak25`, the cut bytes zero and never sent), or 35 bytes at T2 (`stark8::hash::Keccak35`: W(x) = K(x ‖ 0x00) ‖ K(x ‖ 0x01)[0..3], two Keccak-256 calls) |
| transcript | a Keccak-256 chain (`stark8::transcript`), or at T2 a 280-bit state of W (`stark8::transcript_wide`, squeezes tagged 0x02 and grinds 0x03); field draws by rejection, exactly uniform; a K draw takes three words of one squeeze |
| hash in the circuits | Poseidon2 over Goldilocks, width 8, x^7 (`spec/poseidon2`), for the transfer; Poseidon (`spec/attest8/poseidon.txt`) for the attestation |

## 1.2 The transcript order

Prover and verifier follow one order (`stark8/src/stark/prove.rs`, `verify.rs`):

1. absorb the label `NONOS-STARK8`, the parameter set (seven words, and the random-row margin when
   it is not 2), the shape of the AIR (width, rows, degree, constraint count), its statement, one
   digest of its periodic columns and one of its row sets;
2. commit the trace, its last 2q + margin rows random (2 in format 8, 7 in T1 and T2); draw α;
3. compute the composition H on a coset of at least its degree, a coset of n points at a time;
   cut it at stride s = n - (q + 1) into masked chunks; commit them beside a mask G; draw z off the
   trace domain and the evaluation coset;
4. absorb the trace at z and gz and every chunk at z; grind; draw γ for each column, γ'' for each
   chunk, then δ, which weights the gz terms (section 1.4);
5. run FRI at radix 8 on the DEEP polynomial plus G, a grind before each folding challenge and one
   before the query draw; send the last layer as coefficients;
6. open the trace and composition rows, and the leaf of each FRI layer, at every query position.

The verifier checks the composition identity at z, `Σ_j z^(js) H'_j(z) = H(z)` with H(z)
recomputed from the claims, then FRI, then the DEEP value of each query against the first layer of
FRI. `ref/transcript.py` states every absorb, draw and grind; the `kat.txt` of each pinned proof
lists every challenge it draws, and the tests of the engine and the reference reproduce it draw by
draw.

The same order as a sequence of rounds (`ref/stark.py`, `ref/fri.py`); the verifier replays the
transcript from the proof and draws every challenge itself:

```mermaid
sequenceDiagram
    participant P as Prover
    participant T as Transcript
    participant V as Verifier
    P->>T: absorb NONOS-STARK8, the parameter set, the AIR shape,<br/>the statement, the periodic and row-set digests
    P->>T: trace root, last 2q + margin rows random
    T-->>P: α
    P->>T: composition root, masked chunks beside the mask G
    T-->>P: z, off the trace domain and the evaluation coset
    P->>T: trace at z and gz, every chunk at z
    P->>T: DEEP grind nonce
    T-->>P: γ for each column, γ'' for each chunk, then δ
    loop each FRI fold, radix 8
        P->>T: FRI layer root
        P->>T: commit grind nonce
        T-->>P: folding challenge β
    end
    P->>T: last layer as coefficients
    P->>T: query grind nonce
    T-->>P: query positions
    P->>V: openings at every query: trace row, composition row, the leaf of each FRI layer
    Note over V: Σ_j z^(js) H'_j(z) = H(z), H(z) from the claims,<br/>then FRI, then the DEEP value of each query<br/>against the first layer of FRI
```

## 1.3 Constraints

An AIR states transitions over a two-row window, row constraints and boundaries, all batched by
powers of α. A row constraint holds on a chosen set S of rows and is divided by
Z_S(x) = Π_(i∈S) (x - g^i) (`stark8/src/stark/rowsets.rs`); its quotient is a polynomial exactly
when it vanishes on S. The sets, and which set each constraint uses, are absorbed into the
transcript. The committed domain is n · 2^b whatever the constraint degree, since the quotient is
split into chunks of degree below n; a transition of degree d costs only transient evaluation work
on about d · n points.

## 1.4 DEEP

The DEEP polynomial batches the trace quotients at z and gz and the quotients of the chunks at z:

    f = Σ_i γ_i q_i^z + δ Σ_i γ'_i q_i^gz + Σ_j γ''_j h_j

Every set, format 8, T1 and T2, draws W + K + 1 + W coefficients for W columns and K chunks,
in the order γ, γ'', δ, γ' (`Params::pair_gammas`); a query takes two row sums, `Σ_i γ_i v_i`
and `Σ_i γ'_i v_i`. The coefficients are then uniform on an affine space and BCIKS20 Theorem 1.6
applies as stated, error ε + 1/|K| ≤ 2ε, charged as two lines
([03-soundness.md](03-soundness.md) section 3.4). Before 2026-12-14 T1 and format 8 set γ' = γ,
with one row sum a query, under an argument no published theorem covers; no set does so now.

## 1.5 Grinds

Every grind is one nonce: the prover searches for the least n whose hash with the state has g
leading zero bits, and the draw after it is squeezed from the state with n absorbed. So a fresh
draw after a grind costs a prover 2^g hashes, and the grind is credited in full.

## 1.6 Parameter sets

| | format 8 set | T1 set | T2 set |
|---|---|---|---|
| held in | `spec/format8/params.txt` | `spec/t1/shape.txt` | `spec/t2/shape.txt` |
| used for | the attestation (`spec/attest8`), the transfer at rate 2^-3 (`spec/transfer8`) | the transfer, the previous pool set (`spec/t1`) | the transfer the pool verifies on chain (`spec/t2`) |
| rate | 2^-3 | 2^-7 | 2^-9 |
| queries | 54 | 23 | 27 |
| grinds: query, commit, DEEP | 20, 20, 20 | 20, 20, 20 | 24, 24, 24 |
| FRI | radix 8, final degree below 2^3 | radix 8, final degree below 2^6 | one fold, final degree below 2^8 |
| digests and transcript state | 32 bytes | 25 bytes | 35 bytes |
| wire | version 1 | version 2, compact | version 2, compact |
| summed bits | 100.39 at the caps | 100.24 | 141.4 |

An AIR is admitted only within the caps of `spec/format8/params.txt`: 2^19 rows, a 2^22 domain,
degree 16, 1024 constraints and boundaries, 4,096 rows over every row set. Prover and verifier both
refuse anything beyond them (`stark8/src/stark/caps.rs`).

## 1.7 The wire

Big-endian, every count fixed by the AIR and the parameter set (`stark8/src/wire/`). A decoder
refuses a wrong magic or version, any length but the exact one, and any element at or above p, so a
proof has one encoding.

- **Version 1** sends every opening with its own authentication path.
- **Version 2**, compact, keeps the head of version 1; then per tree (trace, composition, each FRI
  layer) it sends every distinct opened leaf once, ascending, and one multiproof of the paths of
  the tree. The positions come from replaying the transcript of the head (`stark8/src/stark/replay.rs`),
  so every count is known before it is read. Decoding rebuilds the full proof, which the same
  verifier checks.

The head, in order: magic and version, the trace and composition roots, the trace at z and gz,
the chunks at z, the DEEP nonce, each FRI root, each commit nonce, the last layer, the query nonce;
then the openings. `spec/t1/shape.txt` and `spec/t2/shape.txt` record every count the encoding depends on.

```mermaid
flowchart TD
    subgraph HEAD["the head, version 1 and version 2"]
        direction TB
        H1["magic and version"] --> H2["trace root, composition root"]
        H2 --> H3["trace at z and gz"]
        H3 --> H4["chunks at z"]
        H4 --> H5["DEEP nonce"]
        H5 --> H6["each FRI root"]
        H6 --> H7["each commit nonce"]
        H7 --> H8["last layer"]
        H8 --> H9["query nonce"]
    end
    HEAD --> V1["version 1: every opening<br/>with its own authentication path"]
    HEAD --> R["replay the transcript of the head<br/>(stark8/src/stark/replay.rs):<br/>every position and count known"]
    R --> V2["version 2, compact: per tree<br/>(trace, composition, each FRI layer)<br/>every distinct opened leaf once, ascending,<br/>and one multiproof of the paths"]
    V2 --> D["decoding rebuilds the full proof"]
    V1 --> VER["the same verifier"]
    D --> VER
```
