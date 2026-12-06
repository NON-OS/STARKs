# ci

Generators and checks CI runs; each generator takes `--check` and exits 1 if its committed output
differs.

| script | role |
|---|---|
| `gen_vyper_*.py`, `vyq*.py`, `vyd.py`, `vyexpr.py`, `vygen.py` | the generated Vyper parts |
| `gen_yul_*.py`, `yul_*.py`, `yulexpr.py`, `yulcompact.py` | the generated Yul parts |
| `t1shape.py` | every count the generators take from `spec/t1/shape.txt` |
| `one_home.py` | each published quantity has one home |
| `docs_standard.py` | module headers, READMEs, NatSpec, no em dash, the recursion layer named as such; long files reported |
| `vector_agree.py`, `emit_agree.py` | pinned vectors agree across emitters |
| `reproduce8.py` | the format 8 binaries build byte for byte from two clean trees |
| `bench.py` | the prover benchmark table in the README |
