# What is proven

The statements this repository proves, their public words, and where each is verified.


Every statement is a circuit with its own public words, its own compiled program image and its own
pinned proofs in `spec/`. A verifier holds the image, the periodic root and the accepted parameter
identities, and refuses everything else before it reads a proof.

| statement | public words | what it says | where it is verified |
|---|---:|---|---|
| **transfer** | 36 | two notes spent and two created, values balanced, fee paid, nullifiers derived from the spender's key | the pool `0xD0dB…d541` |
| **transfer with not-before** | 37 | the transfer, settled no earlier than a stated time on a 600-second grid | the production pool `0xaEe5…e1cb` |
| **claim** | 38 | the transfer, with the two input notes' value sums made public | a claim verifier in the contracts repository, not yet deployed |
| **attestation** | 9 | a context digest of a given kind is a slot of a 256-slot policy tree | the NØNOS kernel's boot and spawn gates, and [verify.nonos.software](https://verify.nonos.software) |
| **activity** | 18 | one key spent k (1 to 4) different notes in a week, with a weekly tag, a payout and a key commitment | the rewards contracts, not yet deployed |

## Notes, keys and nullifiers

Everything is built from one compression, `compress(l, r)`: the rate lanes after permuting
`[l | r]`. A domain tag is `tag(v) = [v, 0, 0, 0]`.

```mermaid
flowchart TB
    classDef secret fill:#0f172a,stroke:#f43f5e,color:#ffe4e6,stroke-width:2px
    classDef derived fill:#0f172a,stroke:#22d3ee,color:#e2e8f0,stroke-width:2px
    classDef public fill:#fef3c7,stroke:#d97706,color:#78350f,stroke-width:2px

    SK["sk"]:::secret
    SPK["spend_pk = compress(sk, tag SPND)"]:::derived
    NK["nk = compress(sk, tag NULL)"]:::secret
    OC["owner = compress(spend_pk, blinding)"]:::derived
    CM["cm = compress([v_lo, v_hi, asset, tag NOTE], owner)"]:::public
    NF["nf = compress(compress(nk, cm), [leaf_index, live or DEAD, 0, 0])"]:::public

    SK --> SPK --> OC --> CM
    SK --> NK --> NF
    CM --> NF
```

- **The leaf index is in the nullifier.** Two identical notes commit identically, and the position
  keeps their nullifiers apart. A dummy input writes a dead marker beside its position, so its
  nullifier never equals a live note's.
- **Every payment has two inputs and two outputs,** with dummies filling the shape, so a one-note
  payment looks like a two-note payment.
- **Notes live in an append-only Merkle tree;** the pool records spent nullifiers and refuses a
  second use.

## The copy constraint takes two rounds

Cells that must be equal are tied by a grand product over `(value + β·id + γ)`. That argues
nothing if the prover knows β and γ before building the trace, so the region columns are committed
first, β and γ are drawn from the transcript against that root, and only then are the permutation
columns built and committed.

```mermaid
sequenceDiagram
    autonumber
    participant P as Prover
    participant T as Transcript
    P->>T: header (parameter identity), publics, region root
    T-->>P: beta, gamma
    P->>T: permutation root
    T-->>P: composition coefficients
    P->>T: composition root
    T-->>P: out-of-domain point z
    P->>T: frame at z and g·z, periodic claims, DEEP grind nonce
    T-->>P: independent DEEP coefficients
    P->>T: FRI roots (radix 8), final layer, commit grinds
    P->>T: query grind, eight chained nonces
    T-->>P: query positions, shared by FRI and the consistency check
```

The full order of every absorb, draw and grind is in [docs/17-transcript.md](17-transcript.md).
