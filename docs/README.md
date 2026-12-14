# The documents

Eleven documents, each with one subject. Each cites the others by file and section.

```mermaid
flowchart TB
    P["01 protocol<br/>fields, transcript, sets, wire"] --> S["02 statements<br/>the transfer and the attestation"]
    P --> SO["03 soundness<br/>every round, Lean, assumptions"]
    P --> ZK["04 zero knowledge<br/>masks, salts, simulator"]
    S --> V["05 verifiers<br/>Rust, Python, Vyper, Yul"]
    SO --> V
    V --> G["06 gas<br/>the measured record"]
    P --> PR["07 prover<br/>time, memory, grinds"]
    ZK --> CT["09 timing on secret values"]
    PR --> CT
    V --> R["08 reproducibility<br/>pins, commands, the gate"]
    PR --> R
    SO --> C["10 claims<br/>each claim against its evidence"]
    ZK --> C
    G --> C
    R --> C
```

An arrow reads "is built on". Start with 01 for the construction, 03 for the security argument,
and 10 for what is claimed and how to check it.

| document | what it holds |
|---|---|
| [01 Protocol](01-protocol.md) | the fields, hashes, transcript order, constraints, DEEP, grinds, parameter sets and wire |
| [02 Statements](02-statements.md) | the attestation and the transfer: public words, notes, tree, what each proves |
| [03 Soundness](03-soundness.md) | every round charged and summed, the T1 and T2 sets, the Lean theorems, the assumptions |
| [04 Zero knowledge](04-zero-knowledge.md) | Lemma U, the margin of random rows, the masks, the salts, the simulator, the entropy |
| [05 Verifiers](05-verifiers.md) | the gate, the engine, the Python reference, the Vyper and Yul verifiers, the entry, the fuzz |
| [06 Gas](06-gas.md) | the measured gas at T1 and T2, where it goes, what was tried and dropped |
| [07 Prover](07-prover.md) | prover time and memory, the grinds against the tail, parallelism, forged proofs |
| [08 Reproducibility](08-reproducibility.md) | every pin and its hash, the commands that rebuild it, the gate and the CI jobs |
| [09 Timing on secret values](09-constant-time.md) | the secret paths in Rust and wasm, what holds, what does not, the CI check |
| [10 Claims](10-claims.md) | six public claims, each with its verdict, its evidence and its command |
| [11 Review](11-review.md) | the adversarial review of December 2026: 23 findings, what was done, what holds each |

The project front page is the [README](../README.md); the changes are in the
[CHANGELOG](../CHANGELOG.md).
