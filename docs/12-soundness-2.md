# 12. Soundness, part 2 of 2

Continued from [12-soundness.md](12-soundness.md).

### 3.7 Hash collisions

Merkle commitments keep all 32 bytes of each Keccak-256 digest. After 2^w hash evaluations a
collision is at most 2^(2w - 257) likely, 2^-97 at w = 80. Poseidon commitments in the circuit
keep four field elements, about 256 bits.

## 4. Values

The balance region is sound over the integers, not only modulo p: every value, limb, room and
carry is range-checked, and the closing constraints then force integer conservation
([03-values.md](03-values.md), and `Shield.LimbBalance` in Lean).

## 5. What is assumed

- Fiat-Shamir in the random-oracle model, with Keccak-256 for the transcript.
- The provable column rests on BCIKS20 (Johnson radius). The BCHKS25 margins in Section 2 rest on
  a preprint (ePrint 2025/2055) and are not used in any published figure.
- The capacity heuristic rests on the up-to-capacity proximity conjecture, which is disproved
  (ePrint 2025/2046, 2026/782); it is not a security level.
