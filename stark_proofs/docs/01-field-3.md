# 01. The field, part 3 of 3

Continued from [01-field-2.md](01-field-2.md).

## 6. Encoding

**Rule 6.1.** A base element is written as 8 bytes, little endian, canonical. A reader refuses a
word $v \ge p$. It never reduces it.

| reader | location |
|---|---|
| proof codec, rounds | `stark_proofs/src/proof_wire/read_rounds.rs:48` |
| proof codec, base half | `nonos-stark/src/air/wire/deserialize_ext.rs:41` |
| sealed opening | `note_seal/src/format.rs` (`Opening::from_bytes`) |

An extension element is $`c_0`$ then $`c_1`$, 16 bytes. Refusing a non-canonical word gives every
element one encoding, so two byte strings never decode to one proof or one note.

A digest of four elements is packed differently in two places, and each is stated where it is
used: the note tree and the pool pack the four limbs as one 256-bit little-endian integer
(`stark_proofs/src/shield/imt/hash.rs:54`), and the client prints digests big endian with limb 0
in bytes 24 to 32. 13-codec.md gives the proof's own
layout.
