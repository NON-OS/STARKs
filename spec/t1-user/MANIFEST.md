# A user transfer at the T1 set, NPW1 golden vectors

The user transfer of `air8::shield::user` (its own key, notes, tree and insert; tree depth 26) as NPW1 bytes (`witness.npw`, layout in `air8/src/shield/input.rs`), its proof at the T1 set from the entropy `t1 user golden vector` (`proof.bin`, compact wire, 25-byte Keccak digests) and its 80 public words (`words.json`). A page proves with entropy of its own; this one is fixed so the bytes reproduce. Under `invalid/`, one witness per refusal of `air8::shield::check`, its file named with the refusal code: 2 a path or key that does not rebuild the note root, 4 the insert root, 6 a nullifier named spent, 7 a position past 8n + 3, 9 unbalanced values, 11 a public amount at 2^61. Written by `emit_t1_user` of `t1lab`.

| file | bytes | keccak256 |
|---|---|---|
| witness.npw | 3072 | `b18b7921ea7eaadf2b41e7196707f486db7dd83a8bb4a974abee89c2bd4142fd` |
| proof.bin | 52551 | `4fdfce294d9033b4d1c1eb203ea06e68bb584ca52251eaf85fc8b5a6b5584900` |
| invalid/2-wrong-path.npw | 3072 | `eedba48a8ede818876f6d7ff85b8f09389158a0ad407ba82d7705b934c5d8b91` |
| invalid/2-wrong-key.npw | 3072 | `da902e62d6139718426a45d98f73fedfd1d830bffabac22204af7bcc3db6dc0c` |
| invalid/4-wrong-insert-root.npw | 3072 | `a62cd97b0fd08eacf15cbbedb65def8d7bdec3700e7f3d08900bf58980a1a30d` |
| invalid/6-spent-note.npw | 3104 | `34c9d2046639dacb612219124fa60f2b94dae8cf8affe21a80955392a228dd23` |
| invalid/7-position-past-bound.npw | 3072 | `1e986c9075ce68f8799d6fc72467cc476ab2dcb84f28bf44e6932fcb3250f67d` |
| invalid/9-unbalanced.npw | 3072 | `cfa1f3c4ff0c91495f58c2adf66dc1e690f88bc5a23746a8f06f73137ff309dd` |
| invalid/11-amount-past-limit.npw | 3072 | `9d8c8ac98d16642df7a55fed990910c73da19d5be7efaa6cf8fc167620d8d65f` |
