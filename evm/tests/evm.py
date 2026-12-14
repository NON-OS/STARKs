# NONOS Operating System (AGPL-3.0-or-later)
"""Compile a Solidity contract with the pinned solc and deploy it on
titanoboa's local EVM. Nothing leaves the process: no network, no chain."""
import glob
import json
import os

import boa
import solcx
import solc_pin

SOLC = "0.8.28"
# The optimizer tuned for the gas of a call rather than the size of the code: every
# part stays under the 24,576-byte limit, and each verify costs about 22,000 less.
RUNS = 1_000_000
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# The transfer set: T1 by default, T2 (Keccak35) with NONOS_SET=t2.
X = "T2" if os.environ.get("NONOS_SET") == "t2" else "T1"
from t1shape import LAST  # noqa: E402


def deploy(path, name, via_ir=True, optimize=True):
    """via_ir=False compiles by the legacy pipeline, which keeps a generated
    Yul block as written; the IR optimizer can spill such a block's values
    to memory and double its cost. optimize=False leaves a long generated
    block to the assembler alone: the optimizer adds nothing to it and needs
    more memory than a runner has."""
    solc_pin.pinned()
    extra = {"optimize": True, "optimize_runs": RUNS} if optimize else {}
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
    solc_pin.pinned()
    out = solcx.compile_files(
        [os.path.join(ROOT, path)], output_values=["abi", "bin"], solc_version=SOLC,
        optimize=True, optimize_runs=RUNS, via_ir=True, base_path=ROOT, allow_paths=[ROOT],
    )
    c = out[next(k for k in out if k.endswith(":" + name))]
    ctor = next(x for x in c["abi"] if x["type"] == "constructor")
    types = [i["type"] for i in ctor["inputs"]]
    addr, _ = boa.env.deploy_code(bytecode=bytes.fromhex(c["bin"]) + encode(types, args))
    return boa.loads_abi(json.dumps(c["abi"]), name=name).at(addr)


# The row rules' parts, as many as ci/gen_yul_rules.py writes.
RULES = len(glob.glob(os.path.join(ROOT, "src", f"{X}Rules*.sol")))
# The Yul verifier's parts, in its order: each contract, whether by
# the IR pipeline, whether optimized. T1Deep carries the transcript's replay
# too (it inherits T1Replay), so the two share one address and the second
# call is warm.
# A set whose last layer is split (ci/t1shape.py SPLIT) checks it in two
# parts after the others, and its FRI part, which returns the last fold of each
# query, is not optimized: the optimizer runs it out of stack slots.
SPLIT = LAST > 64
YUL_PARTS = ([(f"{X}Replay", False, True), (f"{X}Merkle", True, True), (f"{X}Deep", False, True), (f"{X}Fri", False, not SPLIT),
              (f"{X}Periodic", False, False), (f"{X}Lane0", False, False), (f"{X}Lane1", False, False),
              (f"{X}Transitions", False, False)] + [(f"{X}Rules{k}", False, False) for k in range(1, RULES + 1)]
             + [(f"{X}Inverses1", False, False), (f"{X}Inverses2", False, False), (f"{X}Rest", False, False)]
             + ([(f"{X}Last1", False, True), (f"{X}Last2", False, True)] if SPLIT else []))
SHARED = {f"{X}Replay": f"{X}Deep"}


def yul_parts():
    """The part contracts, deployed, in the verifier's order; a part
    another contract carries is that contract."""
    made = {n: deploy(f"src/{n}.sol", n, via_ir=ir, optimize=opt)[0] for n, ir, opt in YUL_PARTS if n not in SHARED}
    return [made[SHARED.get(n, n)] for n, _, _ in YUL_PARTS]
