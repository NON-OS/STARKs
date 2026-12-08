# ct_probe

The secret paths of the prover as exported functions: the field operations, the swap by a
position bit (`air8::shield::tree::cswap`) and the walk up a spent path, each with inlining
stopped at its edge. `ci/ct_check.py` reads the x86-64 and wasm32 builds instruction by
instruction and fails on a conditional branch that is not loop control
([docs/09](../docs/09-constant-time.md)).

    cargo build --release && cargo build --release --target wasm32-unknown-unknown
    python3 ../ci/ct_check.py target/release/libct_probe.so \
        target/wasm32-unknown-unknown/release/ct_probe.wasm
