# 28. The gas floor of the T1 verifier

Status: measured on the pinned T1 proof (`spec/t1`), the Yul verifier
(`evm/src/T1VerifierYul.sol`) on titanoboa's local EVM. `python3 evm/gas_profile.py` regenerates
every figure here.

## 1. The floor

Since EIP-7623 a transaction pays the greater of two prices for its calldata:

    21,000 + max(4z + 16n + E, 10z + 40n)

with z zero bytes, n nonzero bytes and E the execution gas. The verify call carries the 58,410-byte
proof and the 66 public words: 60,612 bytes, 2,185 of them zero, 58,427 nonzero. So:

| | gas |
|---|---:|
| the floor, 21,000 + 10z + 40n | **2,379,930** |
| the standard price without execution, 21,000 + 4z + 16n | 964,572 |
| E at which the floor binds, 6z + 24n | **1,415,358** |
| E of the Yul verifier | 1,936,120 |
| the call today, Yul | 2,900,692 |

No verifier of this proof can cost less than 2,379,930 gas. The Yul verifier is 520,762 gas
above that: once E falls to 1,415,358 the floor binds, and a cheaper verifier no longer lowers the
bill. That is the target for path A, the cuts that leave the proof's bytes unchanged: 27% of E.

Below the floor, only the proof's bytes count, at 40 gas a nonzero byte. Those are the levers of
[docs/22](22-format8-on-chain.md) (rate, query count, digest length), which change the proof and
its soundness; this note does not use them.

## 2. Where the gas goes

Every opcode the call runs is charged to the part contract running it, its memory expansion and
Keccak words included; a call's own charge goes to the caller, its callee's work to the callee.
The opcodes account for 1,934,776 gas; the other 1,344 are spent inside four MODEXP precompile
calls (EIP-2565, 336 each), the field inversions in DEEP, the periodic columns and the divisors.
Every gas of E is attributed.

| stage | Keccak | field | calldata | memory | stack, ALU, control | calls | total |
|---|---:|---:|---:|---:|---:|---:|---:|
| verifier frame, 16 calls | 0 | 1,972 | 36,240 | 26,882 | 28,069 | 41,600 | 134,763 |
| transcript | 5,496 | 1,399 | 2,258 | 3,568 | 51,435 | 0 | 64,156 |
| multiproofs, 4 trees | 56,994 | 520 | 10,638 | 26,879 | 373,604 | 0 | 468,635 |
| DEEP | 0 | 56,317 | 27,055 | 9,780 | 284,614 | 100 | 377,866 |
| FRI | 0 | 72,514 | 5,428 | 41,384 | 352,117 | 0 | 471,443 |
| composition at z, 12 parts | 0 | 77,052 | 27,362 | 103,806 | 209,393 | 300 | 417,913 |
| **all** | **62,490** | **209,774** | **108,981** | **212,299** | **1,299,232** | **42,000** | **1,934,776** |

"Field" is `MULMOD`, `ADDMOD`, `MUL` and `MOD`; "calldata" is `CALLDATALOAD` and `CALLDATACOPY`;
"memory" is `MLOAD`, `MSTORE`, `MCOPY` and return data; "calls" is `STATICCALL`, cold at 2,600 for
each of the 16 parts and warm at 100 for MODEXP.

## 3. What the verification needs

The work the proof asks for is small beside its overhead:

- **Hashing.** 1,362 Keccak calls cost 62,490 gas: 109 in the transcript and 1,253 in the
  multiproofs, one for each opened leaf and each node the walk computes.
- **Arithmetic.** 38,803 field opcodes cost 209,774 gas. Lazy reduction (`ci/yulexpr.py`) already
  leaves most products as plain `MUL` and reduces once.
- **The parts.** 16 cold calls cost 41,600 gas; the 24,576-byte code limit sets the count.

With the four MODEXP calls these are 315,608 gas, 16% of E. The other 1,620,512 is stack, ALU,
control, memory and calldata traffic around them, 496,415 opcodes in all. Per unit of work:

| stage | opcodes | per unit of work |
|---|---:|---|
| multiproofs | 128,008 | 102 per Keccak call |
| FRI | 149,346 | 11.7 per field opcode |
| DEEP | 118,205 | 11.6 per field opcode |
| composition at z | 114,199 | 7.6 per field opcode |

## 4. Path A

The floor is reached by removing 520,762 gas of that overhead, with the proof, the transcript
and the soundness unchanged. In order of the overhead each stage carries:

1. **Multiproofs, 373,604 gas of overhead.** A node's walk is 102 opcodes around one Keccak
   call: the queue's heap-index bookkeeping, the sibling test, and the 25-byte digest mask applied
   at each read and each write. Candidates: the mask applied once, where a digest enters the
   queue; and the levels of trees of one depth walked as unrolled code, since every heap index of
   a level is fixed once the keys are sorted.
2. **FRI, 352,117 gas.** The 52 folds' inverse DFTs and the Horner in r over F_p^3, at 11.7
   opcodes a field opcode. Candidate: fewer copies of each extension product's operands, which
   the stack column measures.
3. **DEEP, 284,614 gas.** One row sum a query against the 60 coefficients
   ([27-deep-delta.md](27-deep-delta.md)), at 11.6 opcodes a field opcode and 27,055 gas of
   calldata reads. Candidate: the same as FRI's.
4. **Composition at z, 209,393 gas, and 103,806 gas of memory.** The 12 parts take the claims
   and pass their results through memory. Candidate: fewer, larger parts, which cut the memory
   traffic and the cold calls together, as far as the code limit allows.
5. **The frame, 134,763 gas.** 36,240 gas copies the proof's regions from calldata to build the
   parts' calls, 26,882 is memory traffic, and 41,600 the 16 cold calls. An EIP-2930 access list
   naming the parts makes each call warm for 2,400 gas paid up front: 100 saved a part, 1,600 in
   all.

Each cut is measured by `evm/gas_profile.py` and kept only if `spec/t1` is still accepted and
every tampering test still refuses. Once E is at or below 1,415,358, further execution cuts no
longer lower the bill.

## 5. Reproduce

    python3 evm/gas_profile.py --json profile.json
    cd evm/tests && python -m pytest -q -s test_t1_yul_verifier.py
