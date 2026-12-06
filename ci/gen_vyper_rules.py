# NONOS Operating System (AGPL-3.0-or-later)
"""Straight-line Vyper for the transfer's row rules, from the program air8
emits (evm/vyper/transfer_rules.vy): each op a three-address statement on
the claims, each rule's value times its power of alpha added to its row
set's sum. The rules are cut into parts, one contract each, so every part
stays within 24,576 bytes.

    python3 ci/gen_vyper_rules.py [--check]

Writes evm/vyper/rules_part<k>.vy; with --check, exits 1 if any differs."""

import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "evm", "vyper", "transfer_rules.vy")
PARTS = 4
HEAD = '''# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The transfer's row rules, part {k} of {n} (generated)
@notice Written by ci/gen_vyper_rules.py from transfer_rules.vy: rules {a} to
        {b}, each times the next power of alpha, added to its row set's sum.
        Every input must be below p (the caller checks): f3 is unchecked.
"""

import f3

P: constant(uint256) = 18446744069414584321


@external
@view
def part(tz: uint256[153], tgz: uint256[153], words: uint256[66], alpha: uint256[3], pw0: uint256[3], sets0: uint256[126]) -> (uint256[126], uint256[3]):
    sets: uint256[126] = sets0
    p0: uint256 = pw0[0]
    p1: uint256 = pw0[1]
    p2: uint256 = pw0[2]
    aid: uint256 = 0
    for i: uint256 in range(48, 53):
        if words[i] != 0:
            aid = 1
    u0: uint256 = 0
    u1: uint256 = 0
    u2: uint256 = 0
    # Bound: sets and u are f3 outputs, below p, so each sum is below 2^65.
'''


def table(src, name):
    body = re.search(name + r": constant\(uint256\[\d+\]\) = \[(.*?)\]", src, re.S).group(1)
    return [int(x, 0) for x in body.replace("\n", "").split(",") if x.strip()]


def rules():
    """Each rule as (ops, set)."""
    src = open(SRC).read()
    n = int(re.search(r"OPS: constant\(uint256\) = (\d+)", src).group(1))
    ops = [(w >> (16 * i)) & 0xFFFF for w in table(src, "PROG") for i in range(16)][:n]
    consts = [(w >> (64 * i)) & (2**64 - 1) for w in table(src, "CONSTS") for i in range(4)]
    out, cur = [], []
    for op in ops:
        if op >> 12 == 8:
            out.append((cur, op & 0xFFF))
            cur = []
        else:
            cur.append(op)
    return out, consts


def body(rule, consts, temps):
    """Statements for one rule; its value's three coordinates."""
    ops, lines, stack = rule, [], []
    for op in ops:
        code, x = op >> 12, op & 0xFFF
        if code == 0:
            stack.append([f"tz[{3 * x + c}]" for c in range(3)])
        elif code == 1:
            stack.append([f"tgz[{3 * x + c}]" for c in range(3)])
        elif code == 2:
            stack.append([str(consts[x]), "0", "0"])
        elif code == 3:
            stack.append([f"words[{x}]", "0", "0"])
        elif code == 4:
            stack.append(["aid", "0", "0"])
        else:
            b, a = stack.pop(), stack.pop()
            t = f"t{len(temps)}"
            temps.append(t)
            fn = {5: "add3", 6: "sub3", 7: "mul3"}[code]
            lines.append(f"    {t}_0, {t}_1, {t}_2 = f3.{fn}({', '.join(a + b)})")
            stack.append([f"{t}_0", f"{t}_1", f"{t}_2"])
    return lines, stack.pop()


def part(k, rs, consts, first):
    temps, lines = [], []
    for j, (ops, s) in enumerate(rs):
        st, v = body(ops, consts, temps)
        lines += st
        lines.append(f"    u0, u1, u2 = f3.mul3(p0, p1, p2, {', '.join(v)})")
        for c in range(3):
            lines.append(f"    sets[{3 * s + c}] = unsafe_add(sets[{3 * s + c}], u{c}) % P")
        lines.append("    p0, p1, p2 = f3.mul3(p0, p1, p2, alpha[0], alpha[1], alpha[2])")
    decl = [f"    {t}_{c}: uint256 = 0" for t in temps for c in range(3)]
    head = HEAD.format(k=k + 1, n=PARTS, a=first, b=first + len(rs) - 1)
    return head + "\n".join(decl + lines) + "\n    return sets, [p0, p1, p2]\n"


def main():
    rs, consts = rules()
    per = -(-len(rs) // PARTS)
    bad = 0
    for k in range(PARTS):
        text = part(k, rs[k * per:(k + 1) * per], consts, k * per)
        path = os.path.join(ROOT, "evm", "vyper", f"rules_part{k + 1}.vy")
        if "--check" in sys.argv:
            bad += not os.path.exists(path) or open(path).read() != text
        else:
            open(path, "w").write(text)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
