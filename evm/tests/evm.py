# NONOS Operating System (AGPL-3.0-or-later)
"""Compile a Solidity contract with the pinned solc and deploy it on
titanoboa's local EVM. Nothing leaves the process: no network, no chain."""
import json
import os

import boa
import solcx

SOLC = "0.8.28"
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def deploy(path, name, via_ir=True, optimize=True):
    """via_ir=False compiles by the legacy pipeline, which keeps a generated
    Yul block as written; the IR optimizer can spill such a block's values
    to memory and double its cost. optimize=False leaves a long generated
    block to the assembler alone: the optimizer adds nothing to it and needs
    more memory than a runner has."""
    solcx.install_solc(SOLC)
    extra = {"optimize": True, "optimize_runs": 200} if optimize else {}
    out = solcx.compile_files(
        [os.path.join(ROOT, path)], output_values=["abi", "bin"], solc_version=SOLC,
        via_ir=via_ir, base_path=ROOT, allow_paths=[ROOT], **extra,
    )
    key = next(k for k in out if k.endswith(":" + name))
    c = out[key]
    addr, _ = boa.env.deploy_code(bytecode=bytes.fromhex(c["bin"]))
    return boa.loads_abi(json.dumps(c["abi"]), name=name).at(addr), len(c["bin"]) // 2


def gas(contract):
    """Execution gas of the contract's last call."""
    return contract._computation.get_gas_used()


def deploy_args(path, name, args):
    """deploy, with constructor arguments, by the IR pipeline."""
    from eth_abi import encode
    solcx.install_solc(SOLC)
    out = solcx.compile_files(
        [os.path.join(ROOT, path)], output_values=["abi", "bin"], solc_version=SOLC,
        optimize=True, optimize_runs=200, via_ir=True, base_path=ROOT, allow_paths=[ROOT],
    )
    c = out[next(k for k in out if k.endswith(":" + name))]
    ctor = next(x for x in c["abi"] if x["type"] == "constructor")
    types = [i["type"] for i in ctor["inputs"]]
    addr, _ = boa.env.deploy_code(bytecode=bytes.fromhex(c["bin"]) + encode(types, args))
    return boa.loads_abi(json.dumps(c["abi"]), name=name).at(addr)
