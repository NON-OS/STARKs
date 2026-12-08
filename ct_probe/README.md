# ct_probe

The secret paths of the prover as exported functions: the field operations, the swap by a
position bit (`air8::shield::tree::cswap`) and the walk up a spent path, each with inlining
stopped at its edge. `ci/ct_check.py` reads the x86-64 and wasm32 builds instruction by
instruction and fails on a conditional branch that is not loop control
([docs/09](../docs/09-constant-time.md)). The bin `trace_paths` fills the whole transfer trace
on a witness of a fixed public shape with secrets from a seed; `ci/ct_trace.py` runs it under
callgrind for several seeds and fails unless every run executes the same instructions and takes
every conditional jump the same number of times. The bin `ops_paths` does the same for ops 1, 2
and 3 of the device API over NPW1 transfers of one shape that pass the checks (`--gen`: each
input written by one process and read by another, so the heap is laid out alike); `prove_paths`
runs the prover on those transfers up to the transcript: the trace tree, then the quotient to the
composition tree (`stages`). The wasm build exports the same paths (`wasm`: ops 1 to 3, the fill,
the two stages, over a bump allocator) for `ci/ct_wasm.py`, which reads the fuel each burns under
wasmtime.

    cargo build --release && cargo build --release --target wasm32-unknown-unknown
    python3 ../ci/ct_check.py target/release/libct_probe.so \
        target/wasm32-unknown-unknown/release/ct_probe.wasm
    python3 ../ci/ct_trace.py target/release/trace_paths --seeds 4
    python3 ../ci/ct_trace.py target/release/ops_paths --seeds 6 --collect ops_paths::measure --gen
    python3 ../ci/ct_trace.py target/release/prove_paths --seeds 3 --collect ct_probe::stages::comp_stage \
        --gen --gen-with target/release/ops_paths --set-aside-heap
