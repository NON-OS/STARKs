# evm/tests

pytest on titanoboa's local EVM. `evm.py` compiles and deploys (Solidity through solcx, legacy or
IR pipeline per part); `t1shape.py` reads the pinned shape. Each T1 test runs a part on
`spec/t1`, checks its output against the reference or the other language, refuses tampered bytes,
and prints the part's gas.

    cd evm && python -m pytest -q -s
