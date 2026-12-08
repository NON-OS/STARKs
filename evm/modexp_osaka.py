# NONOS Operating System (AGPL-3.0-or-later)
"""The MODEXP calls of one honest T1 verify through the entry, each priced as
titanoboa charges it (Prague, EIP-2565) and as Osaka does (EIP-7883), with
every account cold as a transaction starts (evm/tests/conftest.py).

    python3 evm/modexp_osaka.py [<spec dir>]

Prints the lengths and exponent size of each call, both prices, and the total
difference: what anvil, on Osaka, executes above titanoboa. The proof is
spec/t1 unless another directory of proof.bin and words.json is given."""

import json
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "tests"))
import boa  # noqa: E402
import conftest  # noqa: E402,F401
import eth.vm.forks.berlin.computation as berlin  # noqa: E402
from evm import ROOT, deploy_args, gas, yul_parts  # noqa: E402

SEEN = []
_lengths = berlin.extract_lengths


def lengths(data):
    b, e, m = _lengths(data)
    SEEN.append((b, e, m, int.from_bytes(data[96 + b:96 + b + e], "big").bit_length()))
    return b, e, m


def prices(b, e, m, bits):
    words = (max(b, m) + 7) // 8
    old = max(bits - 1 + 8 * max(e - 32, 0), 1)
    new = max(bits - 1 + 16 * max(e - 32, 0), 1)
    return max(200, words * words * old // 3), max(500, (16 if max(b, m) <= 32 else 2 * words * words) * new)


def main():
    berlin.extract_lengths = lengths
    spec = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "..", "spec", "t1")
    proof = open(os.path.join(spec, "proof.bin"), "rb").read()
    words = json.load(open(os.path.join(spec, "words.json")))["words"]
    parts = [p.address for p in yul_parts()]
    verifier = deploy_args("src/T1VerifierYul.sol", "T1VerifierYul", [parts])
    entry = boa.load(os.path.join(ROOT, "vyper", "t1_entry.vy"), verifier.address, parts)
    assert entry.verify(proof, words)
    total = [0, 0]
    for b, e, m, bits in SEEN:
        p = prices(b, e, m, bits)
        total = [total[0] + p[0], total[1] + p[1]]
        print(f"MODEXP base {b}, exponent {e}, modulus {m} bytes, exponent {bits} bits: {p[0]} Prague, {p[1]} Osaka")
    print(f"E {gas(entry):,} Prague; {len(SEEN)} calls {total[0]:,} Prague, {total[1]:,} Osaka; "
          f"Osaka E {gas(entry) + total[1] - total[0]:,}")


if __name__ == "__main__":
    main()
