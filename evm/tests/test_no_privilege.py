# NONOS Operating System (AGPL-3.0-or-later)
"""The verifiers hold no privileged role: no runtime bytecode here can write
storage, read its caller, change or destroy code, or call out except by a
static call. So there is nothing an owner could pause, upgrade or redirect."""
import glob
import os
import subprocess
import sys

import solcx
import solc_pin

from evm import ROOT, SOLC

# SSTORE, TSTORE, ORIGIN, CALLER, CREATE, CALL, CALLCODE, DELEGATECALL,
# CREATE2, SELFDESTRUCT.
FORBIDDEN = {0x55: "SSTORE", 0x5D: "TSTORE", 0x32: "ORIGIN", 0x33: "CALLER",
             0xF0: "CREATE", 0xF1: "CALL", 0xF2: "CALLCODE", 0xF4: "DELEGATECALL",
             0xF5: "CREATE2", 0xFF: "SELFDESTRUCT"}


# STOP, JUMP, RETURN, REVERT, INVALID, SELFDESTRUCT: execution does not fall
# through them.
HALTS = {0x00, 0x56, 0xF3, 0xFD, 0xFE, 0xFF}


def opcodes(code, trailer):
    """The opcodes execution can reach in runtime code, PUSH data skipped;
    with `trailer`, solc's CBOR metadata cut (its length is the code's last
    two bytes). A byte is reached only by falling through an instruction
    that does not halt, or by a jump, which lands on a JUMPDEST; so after a
    halt the walk resumes at the next JUMPDEST byte. That skips data, such as
    the jump tables Vyper appends, and checks every byte that can run."""
    if trailer:
        code = code[: len(code) - 2 - int.from_bytes(code[-2:], "big")]
    i, live = 0, True
    while i < len(code):
        op = code[i]
        if not live and op != 0x5B:
            i += 1
            continue
        live = True
        yield op
        i += 1 + (op - 0x5F if 0x60 <= op <= 0x7F else 0)
        if op in HALTS:
            live = False


def runtimes():
    solc_pin.pinned()
    out = solcx.compile_files(
        [os.path.join(ROOT, "src", "Attest8Verifier.sol")], output_values=["bin-runtime"],
        solc_version=SOLC, optimize=True, optimize_runs=200, via_ir=True,
        base_path=ROOT, allow_paths=[ROOT],
    )
    for name, c in out.items():
        if name.endswith(":Attest8Verifier"):
            yield name, bytes.fromhex(c["bin-runtime"]), True
    for path in sorted(glob.glob(os.path.join(ROOT, "vyper", "*.vy"))):
        if "@external" in open(path).read():
            out = subprocess.run([sys.executable, "-m", "vyper", "-f", "bytecode_runtime", path],
                                 capture_output=True, text=True, check=True).stdout.strip()
            yield os.path.basename(path), bytes.fromhex(out[2:]), False


def test_no_verifier_can_write_state_or_answer_to_a_caller():
    seen = 0
    for name, code, trailer in runtimes():
        ops = set(opcodes(code, trailer))
        assert 0xF3 in ops, f"{name}: the walk found no RETURN"
        bad = {FORBIDDEN[op] for op in ops if op in FORBIDDEN}
        assert not bad, f"{name}: {sorted(bad)}"
        seen += 1
    assert seen >= 8
