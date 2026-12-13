# 9. Timing on secret values

The paths a prover runs on secret values: the key chain (sk to nk to pk), the note commitment, the
nullifier, the path of a spent note, the trace the prover fills, and the wipe of a parsed NPW1
witness. Each was read in its source and in what it compiles to, x86-64 (`--release`, fat LTO,
one codegen unit) and `wasm32-unknown-unknown` (the same, as `nox_prove_wasm` builds), looking for
a branch, a loop bound or a memory index that depends on a secret. The question is local timing
(a process sharing the core or the cache, a page script measuring a proof): nothing here is sent
to a peer before the proof itself, which is zero knowledge (section 4).

## 9.1 Method

A probe crate exports each function with inlining stopped at its edge: the field operations
(`Fp::new`, add, sub, mul, which inline the 128-bit reduction), `nk`, `pk`, `tag`, `cm`, `nf`
(`air8::shield::hash`), `cswap` and `walk` (`air8::shield::tree`). The x86-64 code is read with
`objdump`, the wasm with `wasm-tools print`; every conditional jump (`jcc`; `if`, `br_if`,
`br_table`) is traced to the value it tests.

| function | x86-64 | wasm32 |
|---|---|---|
| `Fp::new`, add, sub, mul | no jump; `cmov`, `adc`, `sbb` | no branch; `select` |
| Poseidon2 rounds, `compress`, `m4` | loop counters only | loop counters only; `__multi3` has no branch |
| `sponge` (nk, pk, nf) | the chunk loop, on the input length | the same |
| `nk`, `pk`, `tag`, `cm` | no jump | no branch |
| `nf` | the allocation check only | the same |
| `cswap` (swap by a position bit) | no jump | no branch |
| `walk` | loop counters only (`cmp` with a constant) | loop back-edges only |

## 9.2 What holds

- **The field.** Add, sub, mul and the reduction compile with no jump on either target: every
  carry and borrow is a `cmov` or `adc` on x86-64 and a `select` in wasm.
- **The hash.** The Poseidon2 permutation has fixed rounds, no table and no index on its state; the
  sponge loops on the input length, which is fixed for each use (4 for nk and pk, 9 for nf).
- **Keys and notes.** `nk`, `pk`, the owner tag and the commitment are straight-line calls into the
  permutation. The asset of an input slot is chosen by the slot, not by a value.
- **Values.** The trace writes each value as 64 bits (`v >> (63 - k) & 1`), a fixed loop with no
  branch on the bit.
- **The spent path.** `tree::walk` and `trace::level` put (node, sibling) in order by bit l of the
  position with `tree::cswap`: each lane moves under a mask (`0 - bit`), so neither the code path
  nor the time depends on the bit. Before, both branched on it (`bt` and `jae` on x86-64, `br_if`
  in wasm), and a process on the same core could learn the position, so which leaf is spent. The
  trace sums the bits of the position as `wt * bit`, with no branch either. The proofs of
  `spec/t1-user` and `spec/nsk1` are the same bytes after the change. The cost, on 10 random
  transfers built, proved and verified on one thread of this container, 5 rounds taken in turn:
  3.782 s before and 3.829 s after on average (+1.2%), with the rounds overlapping (3.69 to
  3.86 s, 3.70 to 3.90 s): within the noise of the measurement.
- **A dummy input.** For a dummy, the nullifier, the trace of its nullifier block, the root
  word and the pre-prove check computed less (no nk or commitment, about four permutations; one
  walk of R_mem), so the time of a proof said whether an input is a dummy. Each now computes both
  and selects by the flag under a mask (`tree::pick`, `tree::pick_u64`), and the position gap is
  masked (`values::gap`). Proofs of 30 random transfers and of 10 wallet transfers (inserts with
  two dummy inputs among them) are the same bytes as before; 10 proofs, 6 rounds in turn, 4.079 s
  before and 4.127 s after on average (+1.2%, rounds overlapping).
- **The prover buffers.** Inside `prove_with` the trace coefficients, the extended trace, the
  quotient, its masked chunks, the composition columns and their extension are each held in a
  `stark::wiped::Wiped`, cleared when dropped on every path out (a refusal too): one memset each,
  kept by `black_box` on the pointer (the release build calls memset in the drop). The FRI layers
  are the DEEP values plus the uniform mask G, which is in the cleared composition columns. The
  trace evaluations at z and gz no longer copy each column. Proofs of 30 random and 10 wallet
  transfers and every golden vector are the same bytes; 10 proofs, 6 rounds in turn, 4.109 s
  before and 4.210 s after on average (+2.5%, rounds overlapping). Volatile stores a word cost
  +7.3% and were dropped for the memset. What the prover derives from the entropy is held the
  same way: the zero-knowledge stream (its seed and last block), the salt seed, each salt message
  and the masks G and rho; the sponge that hashes a seed ends in `Keccak::finalize_clear`, its
  lanes zeroed by volatile stores, and the eight-way salt draws (`keccak256_many_clear`) zero
  their lanes and padded blocks; the verifier path is the same code with the clears compiled
  out (NKA-2026-176).
- **The wipe.** `wipe::wipe` (also `check::wipe`) clears every secret of a witness: the key;
  each input with its blinding, seed, value, position, path and dummy flag; each output with its
  owner tag and value (before, it left the outputs, positions and paths). The witness, the trace
  columns (`wipe::wipe_trace`) and the NPW1 bytes in `shield_kit::handle` and `np_prove_witness`
  are cleared with volatile stores, which the compiler keeps.

## 9.3 What does not

1. **The NPW1 parser stops at the first bad word.** A refused input takes time in proportion to
   the offset of its first word at or past p. The caller wrote the bytes, so this reveals nothing
   the caller lacks; a well-formed witness takes one path.

## 9.4 The wasm build

The module has no branch in the field or the hash (9.1), and the wasm the browser runs is also
checked by running it: `ci/ct_wasm.py` runs the wasm build of `ct_probe` under wasmtime with fuel
metering, a fresh instance for every transfer (four, of one public shape, secrets from seeds),
and reads the fuel each export burns: ops 1 to 3 of the device API (69,971,565), the trace fill
(14,141,318) and the prover to the composition tree (59,916,907,359), the same for every seed. The
AIR is built from the public words before the measure, and the probe allocates from a bump
allocator over memory reserved first, so the allocator takes the same steps for every seed. With
the walk put back to its branch on the position bit, ops 1 to 3 burn different fuel.

Fuel counts operators executed, so a branch on a secret between two arms of equal length burns
the same fuel. With `--branches` the module is rewritten first so each `br_if` keeps two counters
in memory past the heap (how often it ran, how often it was taken) and each `br_table` one per
target, with loads, adds and stores only; the counters are read after every export and must be
the same for every seed. The module has 3,887 sites (3,862 `br_if`, 25 `br_table`, no `if`); the
three exports set 394, 482 and 1,032 counters, the same for four seeds. The check first runs a
small module with a branch between two arms of equal fuel both ways, and refuses to go on unless
the fuel is the same and the counters differ. With the walk put back to a branch whose two arms
each call the node hash, the counters differ at four sites. Whether an engine emits a
conditional move or a branch for `select` is its own choice and is not measured.

## 9.5 The check in CI

`ct_probe` exports the field operations, `cswap` and `walk`; the CI job `timing` builds it for
x86-64 and wasm32 and runs `ci/ct_check.py`, which fails on any conditional jump in the field
operations or `cswap`, and on any in `walk` but loop control: on x86-64 a `jcc` after a `cmp` of a
register with a constant, in wasm a `br_if` that closes a loop. Run on the walk before the swap, it
reports the `bt` / `jae` pair and the `br_if` on the position bit.

The whole trace fill is checked by running it. `trace_paths` fills the trace of a witness with
the public shape of the user transfer and secrets from a seed (the key; each input blinding,
seed, value, position, path and dummy flag, seeds 1 to 4 giving the four dummy pairs; each output
tag and value). `ci/ct_trace.py` runs it under callgrind for four seeds, collecting in the fill
alone with every instruction and every conditional jump counted, executed and taken, and fails
unless the profiles are the same: on this container 3,900,584 instructions for each seed. With
`trace::level` put back to its branch on the position bit, the profiles differ. This covers the
x86-64 build; the wasm build of the fill is held only by the static check of its parts.

The device API is checked the same way: `ops_paths` runs ops 1 (check), 2 (words) and 3
(nullifiers) of `shield_kit::handle` over NPW1 transfers of the shape of the user transfer that
pass the checks, with the key, blindings, seeds, values, positions (so paths) and output tags and
values from a seed. Each input is written by one process and read by another, so the heap is laid
out alike when `handle` runs (in one process, glibc malloc branched on the layout the setup of
each seed left). Six seeds run the same 13,886,955 instructions with the same jump counts; with
the walk put back to its branch on the position bit, they differ.

The prover is checked by running it up to the transcript. `prove_paths` reads an NPW1 transfer
that passes the checks (`ops_paths gen`), fills its trace, takes entropy from a digest of its
bytes, and makes the calls of `prove_with` in its order: `trace_stage` (the zero-knowledge rows,
the interpolation of each column, the extension over L, the salted trace tree) and `comp_stage`
(with alpha fixed, as it is public: the quotient, its masked chunks and mask, their extension,
the salted composition tree). Over three transfers the Rust code runs the same instructions,
calls and jumps: 13,238,310,374 instructions to the trace tree and 9,544,204,412 from the
quotient to the composition tree, glibc set aside; a branch planted on one value of the quotient
shows. Here the code of glibc (every function in `libc.so`, by its object, as the runner names
its heap and copy routines otherwise than this container) is set aside (`--set-aside-heap`):
the AIR of each transfer is built from its public words, so the heap the prover starts from
differs, and the branches of malloc, free and the copies follow it; the calls into glibc still
count. What follows the composition root draws from the
transcript, which is public: the query positions and the grinds take steps that depend on it.

    cd ct_probe && cargo build --release && cargo build --release --target wasm32-unknown-unknown
    python3 ci/ct_check.py ct_probe/target/release/libct_probe.so \
        ct_probe/target/wasm32-unknown-unknown/release/ct_probe.wasm
    python3 ci/ct_trace.py ct_probe/target/release/trace_paths --seeds 4

## 9.6 What each check covers

Every secret path of the prover side and the check in CI that runs over it. Static: `ct_check.py`
reads the compiled export (x86-64 and wasm32). Callgrind: `ct_trace.py` on the x86-64 build,
instructions, calls and jumps (run and taken) the same for every seed. Fuel and counters:
`ct_wasm.py --branches` on the wasm build, fuel and every branch, table target and taken count
the same for every seed. A dash: no check in CI runs it.

| secret path | static | callgrind | fuel | counters |
|---|---|---|---|---|
| field add, sub, mul and reduction | `ct_fp_*`, no branch | in every run below | in every run below | in every run below |
| Poseidon2, `nk`, `pk`, tag, `cm`, `nf` | - (read once, 9.1) | ops 1 to 3, the fill | `ct_ops`, `ct_fill` | `ct_ops`, `ct_fill` |
| the spent path (`cswap`, `walk`, `level`) | `cswap`, `walk` (loop control only) | ops 1 to 3, the fill | `ct_ops`, `ct_fill` | `ct_ops`, `ct_fill` |
| a dummy input (`pick`, `pick_u64`, `gap`) | `pick_u64`, no branch | the fill, seeds 1 to 4 | `ct_fill` | `ct_fill` |
| the trace fill | - | `trace_paths`, 4 seeds | `ct_fill`, 4 seeds | `ct_fill`, 4 seeds |
| device API ops 1 to 3 | - | `ops_paths`, 6 seeds | `ct_ops`, 4 seeds | `ct_ops`, 4 seeds |
| the prover to the composition tree | - | `prove_paths`, 3 transfers, glibc set aside | `ct_stages`, 4 seeds | `ct_stages`, 4 seeds |
| after the composition root (queries, FRI, grinds) | - | - | - | - |
| the wipes (witness, trace, NPW1 bytes, prover buffers, seeds) | - | - | - | - |
| the NPW1 parser on a refused input | - | - | - | - |

The same table as a map, each secret path to the checks that hold it; the dashed paths have no
timing check in CI and are held as the text below says:

```mermaid
flowchart LR
    subgraph PATHS["secret paths"]
        FP["field add, sub, mul, reduction"]
        HS["Poseidon2, nk, pk, tag, cm, nf"]
        SP["the spent path<br/>cswap, walk, level"]
        DU["a dummy input<br/>pick, pick_u64, gap"]
        TF["the trace fill"]
        OPS["device API ops 1 to 3"]
        PR["the prover to the composition tree"]
        AFT["after the composition root<br/>queries, FRI, grinds"]
        WI["the wipes"]
        NP["the NPW1 parser on a refused input"]
    end
    subgraph CHECKS["checks in CI, job timing"]
        ST["static, ct_check.py<br/>x86-64 and wasm32 exports"]
        CG["callgrind, ct_trace.py<br/>x86-64, trace_paths, ops_paths, prove_paths"]
        FU["fuel and counters, ct_wasm.py --branches<br/>ct_fill, ct_ops, ct_stages"]
    end
    FP --> ST
    FP --> CG
    FP --> FU
    HS --> CG
    HS --> FU
    SP --> ST
    SP --> CG
    SP --> FU
    DU --> ST
    DU --> CG
    DU --> FU
    TF --> CG
    TF --> FU
    OPS --> CG
    OPS --> FU
    PR --> CG
    PR --> FU
    AFT -.-> PUB["the transcript is public"]
    WI -.-> REV["review, and the proofs and vectors<br/>the same bytes (9.2)"]
    NP -.-> CW["bytes the caller wrote (9.3)"]
    classDef none stroke-dasharray: 5 4
    class AFT,WI,NP none
```

After the composition root the prover draws from the transcript, which is public. The wipes are
held by review and by the proofs and vectors being the same bytes (9.2), not by a timing check.
The parser stops at the first bad word of bytes the caller wrote (9.3).

What each method cannot see:

- **Static** reads only the exports listed, and finds a jump on a value, not a memory index on
  one (a table read that a cache would show) nor an instruction whose latency follows its operand.
- **Callgrind** runs the x86-64 build of this toolchain only, counts instructions and jumps but
  not the addresses read, and covers the seeds it runs; in the prover, the code of glibc is set
  aside (the calls into it count), as the heap each transfer starts from differs.
- **Fuel** counts wasm operators executed (and the bytes a bulk copy moves): two paths of equal
  length cost the same, and it says nothing of the machine code an engine emits.
- **The counters** see every branch and call the wasm takes, not the addresses it reads, nor
  whether an engine lowers `select` to a branch, nor the time of a single operator.
