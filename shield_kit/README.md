# shield_kit

The shield device API: the T1 transfer of the shielded pool (tree depth 26)
as one request in and one response out, in bytes. It needs no std, no
threads and no clock, so a capsule links it and serves it over any message
channel; the entropy a proof needs comes in the request.

A request is `NSK1`, the op (u16 LE), flags (u16, 0), the body length (u32
LE) and the body. A response is `NSK1`, the status (u32 LE), the body length
and the body. The status is 0, a refusal code of `air8::shield::check`, 10
when the prover refuses, or 64 for a malformed request.

| op | body | response body |
|---|---|---|
| 1 check | NPW1 | empty |
| 2 words | NPW1 | the 80 public words, u64 LE |
| 3 nullifiers | NPW1 | the two nullifiers, 4 u64 LE each |
| 4 prove | 32 bytes of entropy, then NPW1 | the proof, compact wire |
| 5 verify | the 80 words, then the proof | empty; status 0 accepted, 1 refused |

NPW1 is the transfer format of `air8/src/shield/input.rs`, the same the
browser prover takes (`nox_prove_wasm`). A transfer is checked before any
proving; every NPW1 body is zeroed in the request before `handle` returns,
the parsed witness is wiped, and nothing is logged.

    cargo test --release -p shield_kit
    cargo build --release -p shield_kit --lib --target x86_64-unknown-none

The tests run every op on the golden vectors of `spec/t1-user`. The prover
holds about 210 MiB at its peak on one thread (the native figure of the T1
example); a capsule that proves needs that budget.
