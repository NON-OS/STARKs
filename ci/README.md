# ci

Generators and checks CI runs; each generator takes `--check` and exits 1 if its committed output
differs.

| script | role |
|---|---|
| `gen_vyper_*.py`, `vyq*.py`, `vyd.py`, `vyexpr.py`, `vygen.py` | the generated Vyper parts |
| `gen_yul_*.py`, `yul_*.py`, `yulexpr.py`, `yulcompact.py` | the generated Yul parts |
| `t1shape.py` | every count the generators take from `spec/<NONOS_SET>/shape.txt` (`t1` by default, `t2`) |
| `one_home.py` | each published quantity has one home |
| `docs_standard.py` | module headers, READMEs, NatSpec, no em dash, the recursion layer named as such; long files reported |
| `line_ratchet.py` | no `.rs` file over 125 lines grows, no new one appears; `line_ratchet.txt` holds the frozen counts |
| `vector_agree.py`, `emit_agree.py` | pinned vectors agree across emitters |
| `reproduce8.py` | the format 8 binaries build byte for byte from two clean trees |
| `bench.py` | the prover benchmark table in the README |
| `check_axioms.py` | every Lemma U, T1 and T2 theorem on propext and Quot.sound at most (`tools/check.sh`) |
| `verifier_fuzz.py` | mutated T1 and user proofs (bit flips, truncation, swapped leaves and digests, public words, replays at another margin from `emit_margins` of `t1lab`) through the Rust verifier and the chain entry; both must refuse every mutant and agree on every case |
