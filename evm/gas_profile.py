# NONOS Operating System (AGPL-3.0-or-later)
"""Where the Yul T1 verifier's gas goes, opcode by opcode, on the pinned proof
(spec/t1): every opcode the call executes is counted with the gas it is
charged, its memory expansion and Keccak words included, and grouped by the
part contract it runs in. A call's own charge is counted; the gas its callee
spends is counted in the callee, a precompile's as its own class.

    python3 evm/gas_profile.py [--json <out>]

Prints, for each part, its execution gas and the gas of each opcode class,
then the whole call's. Nothing leaves the machine: no network, no chain."""
import argparse
import collections
import json
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "tests"))
import boa  # noqa: E402
from eth.vm import mnemonics, opcode_values  # noqa: E402
from eth_abi import encode  # noqa: E402
from evm import deploy, deploy_args, gas  # noqa: E402

ROOT = os.path.dirname(os.path.abspath(__file__))
SPEC = os.path.join(ROOT, "..", "spec", "t1")
YUL = ([("T1Replay", False, True), ("T1Merkle", True, True), ("T1Deep", False, True), ("T1Fri", False, True),
        ("T1Periodic", False, False), ("T1Lane0", False, False), ("T1Lane1", False, False),
        ("T1Transitions", False, False)] + [(f"T1Rules{k}", False, False) for k in range(1, 6)]
       + [("T1Inverses1", False, False), ("T1Inverses2", False, False), ("T1Rest", False, False)])

NAMES = {getattr(opcode_values, k): getattr(mnemonics, k) for k in dir(opcode_values)
         if k.isupper() and hasattr(mnemonics, k)}

# The opcode classes the floor is argued over (docs/28).
CLASS = {
    "KECCAK256": "keccak", "SHA3": "keccak",
    "MULMOD": "field", "ADDMOD": "field", "MUL": "field", "MOD": "field",
    "CALLDATALOAD": "calldata", "CALLDATACOPY": "calldata", "CALLDATASIZE": "calldata",
    "MLOAD": "memory", "MSTORE": "memory", "MSTORE8": "memory", "MCOPY": "memory",
    "RETURNDATACOPY": "memory", "RETURNDATASIZE": "memory",
    "STATICCALL": "call", "CALL": "call", "DELEGATECALL": "call", "RETURN": "call", "EXTCODESIZE": "call",
    "JUMP": "control", "JUMPI": "control", "JUMPDEST": "control", "PC": "control",
}


def kind(mnemonic):
    if mnemonic in CLASS:
        return CLASS[mnemonic]
    if mnemonic.startswith(("PUSH", "DUP", "SWAP")) or mnemonic == "POP":
        return "stack"
    return "alu"


def instrument(names):
    """Count every opcode of the running VM's computation class; return the
    tally, part name -> class -> [count, gas], and the mnemonic tally."""
    comp = boa.env.evm.vm.state.computation_class
    tally = collections.defaultdict(lambda: collections.defaultdict(lambda: [0, 0]))
    ops = collections.Counter()
    for code, fn in list(comp.opcodes.items()):
        mnem = NAMES.get(code, f"0x{code:02x}")

        def counted(computation, fn=fn, mnem=mnem):
            before = computation.get_gas_remaining()
            kids = len(computation.children)
            fn(computation=computation)
            spent = before - computation.get_gas_remaining()
            part = names.get(computation.msg.code_address, "verifier")
            for child in computation.children[kids:]:
                spent -= child.get_gas_used()
                if int.from_bytes(child.msg.code_address, "big") < 0x100:
                    pre = tally[part]["precompile"]
                    pre[0] += 1
                    pre[1] += child.get_gas_used()
            row = tally[part][kind(mnem)]
            row[0] += 1
            row[1] += spent
            ops[mnem] += spent

        counted.mnemonic = mnem
        comp.opcodes[code] = counted
    return tally, ops


def main():
    a = argparse.ArgumentParser()
    a.add_argument("--json")
    out = a.parse_args().json
    parts = [deploy(f"src/{n}.sol", n, via_ir=ir, optimize=opt)[0] for n, ir, opt in YUL]
    names = {p.address.canonical_address: n for p, (n, _, _) in zip(parts, YUL)}
    v = deploy_args("src/T1VerifierYul.sol", "T1VerifierYul", [[p.address for p in parts]])
    proof = open(os.path.join(SPEC, "proof.bin"), "rb").read()
    words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
    tally, ops = instrument(names)
    assert v.verify(proof, words)
    e = gas(v)
    classes = ["keccak", "field", "calldata", "memory", "stack", "alu", "control", "call", "precompile"]
    print("| part | " + " | ".join(classes) + " | total |\n|---|" + "---:|" * (len(classes) + 1))
    whole = collections.Counter()
    for part in ["verifier"] + [n for n, _, _ in YUL]:
        row = tally.get(part, {})
        g = {c: row.get(c, [0, 0])[1] for c in classes}
        whole.update(g)
        print(f"| {part} | " + " | ".join(f"{g[c]:,}" for c in classes) + f" | {sum(g.values()):,} |")
    print("| **all** | " + " | ".join(f"**{whole[c]:,}**" for c in classes) + f" | **{sum(whole.values()):,}** |")
    data = bytes(4) + encode(["bytes", "uint256[66]"], [proof, words])
    z = data.count(0)
    n = len(data) - z
    print(f"\nE {e:,}, of which the profile attributes {sum(whole.values()):,}")
    print(f"calldata {len(data):,} B, {z:,} zero: the EIP-7623 floor {21000 + 10 * z + 40 * n:,} gas, "
          f"binding at E <= {6 * z + 24 * n:,}; the call {21000 + max(4 * z + 16 * n + e, 10 * z + 40 * n):,}")
    print("top opcodes: " + ", ".join(f"{m} {g:,}" for m, g in ops.most_common(12)))
    if out:
        json.dump({"E": e, "parts": {p: {c: v for c, v in r.items()} for p, r in tally.items()},
                   "opcodes": dict(ops)}, open(out, "w"), indent=1)


if __name__ == "__main__":
    main()
