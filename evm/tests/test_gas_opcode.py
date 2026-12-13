# NONOS Operating System (AGPL-3.0-or-later)
"""ERC-7562 rule OP-012 over the Yul verifier and every part: a pool that
verifies inside validateUserOp runs this code in ERC-4337 validation, where
a bundler drops an operation that reads GAS anywhere but as the gas argument
of the call right after it. Each runtime is walked opcode by opcode, PUSH
data skipped, up to the solc metadata, whose length is its last 2 bytes."""

import boa

from evm import X, yul_parts
from test_t1_yul_verifier import yul_verifier  # noqa: F401  (the fixture)

GAS, CALLS = 0x5A, {0xF1, 0xF2, 0xF4, 0xFA}


def opcodes(code):
    body = code[:-2 - int.from_bytes(code[-2:], "big")]
    out, pc = [], 0
    while pc < len(body):
        op = body[pc]
        out.append((pc, op))
        pc += 1 + (op - 0x5F if 0x60 <= op <= 0x7F else 0)
    return out


def stray_gas(code):
    ops = opcodes(code)
    return [pc for (pc, op), nxt in zip(ops, ops[1:] + [(None, None)]) if op == GAS and nxt[1] not in CALLS]


def test_no_contract_reads_gas_but_for_the_call_after_it(yul_verifier):
    codes = {p.address: boa.env.get_code(p.address) for p in yul_parts()}
    codes[f"{X}VerifierYul"] = boa.env.get_code(yul_verifier.address)
    bad = {name: pcs for name, pcs in ((n, stray_gas(c)) for n, c in codes.items()) if pcs}
    assert not bad, bad
