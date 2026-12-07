# 03. Keys, notes and nullifiers

A shielded payment spends notes it owns and creates notes for its payees. This document defines
the objects that make that possible: the spending secret and the two keys derived from it, the
note and its commitment, the value representation that makes conservation an integer statement,
and the nullifier that retires a note once and only once. For each object it gives the definition the
circuit enforces, the reason each input is there, and the byte encoding at every boundary where
the object leaves a program.

Hash notation is that of [02-poseidon.md](02-poseidon.md): $\mathrm{compress}(\ell, r)$ for
$`\ell, r \in \mathbb{F}_p^4`$ is the rate half of the 32-round permutation applied to
$`\ell \,\|\, r`$, and $\mathrm{tag}(v) = (v, 0, 0, 0)$. A *digest* is an element of
$`\mathbb{F}_p^4`$, written $`(d_0, d_1, d_2, d_3)`$ with $`d_0`$ the low limb.

Code references are to `stark_proofs/src/shield/` unless another path is given.
A wallet computes the same functions and is checked against the same vector
(Section 8).

## 1. Overview

```mermaid
flowchart LR
  classDef secret fill:#fde2e2,stroke:#b42318,color:#1f2937
  classDef public fill:#e0f2fe,stroke:#0369a1,color:#1f2937
  classDef hash fill:#f3f4f6,stroke:#4b5563,color:#1f2937

  sk["sk"]:::secret
  spk["spend_pk"]:::secret
  nk["nk"]:::secret
  bl["blinding"]:::secret
  own["owner"]:::secret
  pubq["value_lo, value_hi,<br/>asset, NOTE_DOMAIN"]:::public
  cm["cm"]:::public
  idx["leaf index,<br/>live or dead"]:::secret
  t["t"]:::secret
  nf["nf"]:::public

  h1(["compress with tag SPND"]):::hash
  h2(["compress with tag NULL"]):::hash
  h3(["compress"]):::hash
  h4(["compress"]):::hash
  h5(["compress"]):::hash
  h6(["compress"]):::hash

  sk --> h1 --> spk
  sk --> h2 --> nk
  spk --> h3
  bl --> h3 --> own
  pubq --> h4
  own --> h4 --> cm
  nk --> h5
  cm --> h5 --> t
  t --> h6
  idx --> h6 --> nf
```

Red boxes stay with the owner. Blue boxes appear on chain: the commitment when the note is
created, the nullifier when it is spent. Six compressions connect them, and the circuit proves
every one of them together with the wiring between them.

## 2. Keys

**Definition 2.1 (spending secret).** A spending secret is a digest
$`\mathit{sk} \in \mathbb{F}_p^4`$.

The client derives it from a 32-byte seed $s$. Limb $i$ is the first value
$`x = \mathrm{le64}\big(\mathrm{BLAKE3}(\texttt{"NOX-SHIELD-SPEND-KEY"} \,\|\, s \,\|\, i \,\|\, c)[0..8]\big)`$,
over a one-byte counter $c = 0, 1, \dots$, that satisfies $x < p$ (
`Secret.fromSeed`). Rejection sampling makes each limb uniform on $`\mathbb{F}_p`$ when BLAKE3 is
modelled as a random oracle. A limb is rejected with probability $(2^{64} - p)/2^{64} < 2^{-32}$,
so the counter almost never passes zero.

**Definition 2.2 (keys).** With the domain constants of Table 1,

```math
\mathit{spend\_pk} = \mathrm{compress}(\mathit{sk}, \mathrm{tag}(\mathtt{SPEND\_DOMAIN})), \qquad \mathit{nk} = \mathrm{compress}(\mathit{sk}, \mathrm{tag}(\mathtt{NULL\_DOMAIN}))
```

(`key/derive.rs:15`, `derive`).

| constant | value | ASCII | defined at |
|---|---|---|---|
| `SPEND_DOMAIN` | `0x5350_4E44` | SPND | `key/domain.rs:9` |
| `NULL_DOMAIN` | `0x4E55_4C4C` | NULL | `key/domain.rs:10` |
| `DEAD_DOMAIN` | `0x4445_4144` | DEAD | `key/domain.rs:21` |
| `NOTE_DOMAIN` | `0x4E4F_5445` | NOTE | `nonos-stark/src/air/poseidon.rs:39` |

*Table 1. Domain constants. Each is a 32-bit ASCII word, so each is a canonical field element.*

$`\mathit{spend\_pk}`$ goes into every note the owner can spend. $\mathit{nk}$ never leaves the
owner and keys the nullifier. Both descend from one secret, and the circuit proves both
derivations from the same witnessed $\mathit{sk}$ in one region (`key/parts.rs:160`,
four depth-one openings of a `MultiMembership`).

The reason for the single root is a double spend. If the nullifier key were an independent
secret, one commitment could be retired under a nullifier per key, and anyone who learned a
commitment could pick a key of their own and retire a note they do not own. The tests
`test/foreign_key.rs` (`a_second_key_cannot_retire_the_note`) and `test/not_owner.rs`
(`a_secret_cannot_spend_a_note_it_does_not_key`) break each tie in turn and check that the
wired circuit refuses.

**Domain words are constants in the circuit.** Each compression absorbs its right operand into a
witness cell. A prover free to choose the absorbed word of the second compression would derive a
different $\mathit{nk}$ down a chain that closes just as well, and so a second nullifier for the
same note. The circuit pins lane 0 of each domain word by a boundary constraint and ties the
three zero lanes of both domain words, together with lanes 2 and 3 of the position word of
Section 5, into one wiring class anchored to zero by a third boundary (`key/parts.rs:86`,
`domain_boundary`, and `key/edges.rs:33`, `domain_zero_cells`). The test
`test/nullifier_domain.rs` (`a_nullifier_key_derived_under_another_word_is_refused`) moves only
that word.

Continued in [03-keys-notes-nullifiers-2.md](03-keys-notes-nullifiers-2.md).
