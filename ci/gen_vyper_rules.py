# NONOS Operating System (AGPL-3.0-or-later)
"""Straight-line Vyper for the transfer's row rules, from the program air8
emits (evm/vyper/transfer_rules.vy): each op a statement on scalar locals
(adds and subtracts inline, a product with a base-field operand as three
multiplications), and each run of rules over one row set batched by Horner
in alpha, times the run's first power, into the set's sum. The rules are cut
into parts, one contract each, so every part stays within 24,576 bytes.

    python3 ci/gen_vyper_rules.py [--check]

Writes evm/vyper/rules_part<k>.vy; with --check, exits 1 if any differs."""

import itertools
import os
import re

from vygen import ROOT, emit, scalar, source, table

PARTS = 4
# A literal, the id, or one element of an input array: used as is.
ATOM = re.compile(r"\d+|aid|(tz|tgz|words|alpha)\[\d+\]")
HEAD = '''# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The transfer's row rules, part {k} of {n} (generated)
@notice Written by ci/gen_vyper_rules.py from transfer_rules.vy: rules {a} to
        {b}, each times its power of alpha, added to its row set's sum.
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
    # Bound: every local below p, so a sum or p plus a difference is below
    # 2^65 and a product of two below 2^128, each reduced at once.
'''


def rules():
    """Each rule as (ops, set)."""
    src = source()
    n = scalar(src, "OPS")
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


class Code:
    """Statements on scalar locals; a value is three expressions, "0" for a
    coordinate known to be zero."""

    def __init__(self):
        self.lines, self.decl, self.n = [], [], 0

    def let(self, exprs):
        if all(ATOM.fullmatch(e) for e in exprs):
            return exprs
        t, self.n = f"t{self.n}", self.n + 1
        self.decl += [f"    {t}_{c}: uint256 = 0" for c in range(3)]
        self.lines += [f"    {t}_{c} = {e}" for c, e in enumerate(exprs)]
        return [f"{t}_{c}" for c in range(3)]

    def add(self, a, b):
        return self.let([y if x == "0" else x if y == "0" else f"unsafe_add({x}, {y}) % P"
                         for x, y in zip(a, b)])

    def sub(self, a, b):
        return self.let([x if y == "0" else f"unsafe_sub(unsafe_add({x}, P), {y}) % P"
                         for x, y in zip(a, b)])

    def mul(self, a, b):
        if a[1:] == ["0", "0"]:
            a, b = b, a
        if b[1:] == ["0", "0"]:
            return self.let(["0" if x == "0" else f"unsafe_mul({x}, {b[0]}) % P" for x in a])
        t, self.n = f"t{self.n}", self.n + 1
        self.decl += [f"    {t}_{c}: uint256 = 0" for c in range(3)]
        self.lines.append(f"    {t}_0, {t}_1, {t}_2 = f3.mul3({', '.join(a + b)})")
        return [f"{t}_{c}" for c in range(3)]


def value(k, ops, consts):
    """A rule's value from its ops, on the claims, words and id."""
    stack = []
    for op in ops:
        code, x = op >> 12, op & 0xFFF
        if code <= 1:
            v = "tz" if code == 0 else "tgz"
            stack.append([f"{v}[{3 * x + c}]" for c in range(3)])
        elif code <= 4:
            base = str(consts[x]) if code == 2 else f"words[{x}]" if code == 3 else "aid"
            stack.append([base, "0", "0"])
        else:
            b, a = stack.pop(), stack.pop()
            stack.append((k.add, k.sub, k.mul)[code - 5](a, b))
    return stack.pop()


def part(k_, rs, consts, first):
    k = Code()
    runs = [list(g) for _, g in itertools.groupby(rs, key=lambda r: r[1])]
    al = ["alpha[0]", "alpha[1]", "alpha[2]"]
    # alpha^L for each run length L, alpha^1 being alpha.
    pows = {1: al}
    for n in range(2, max(len(r) for r in runs) + 1):
        pows[n] = k.mul(pows[n - 1], al)
    for run in runs:
        s = run[0][1]
        h = value(k, run[-1][0], consts)
        for ops, _ in reversed(run[:-1]):
            h = k.add(k.mul(h, al), value(k, ops, consts))
        k.lines.append(f"    u0, u1, u2 = f3.mul3(p0, p1, p2, {', '.join(h)})")
        k.lines += [f"    sets[{3 * s + c}] = unsafe_add(sets[{3 * s + c}], u{c}) % P" for c in range(3)]
        k.lines.append(f"    p0, p1, p2 = f3.mul3(p0, p1, p2, {', '.join(pows[len(run)])})")
    head = HEAD.format(k=k_ + 1, n=PARTS, a=first, b=first + len(rs) - 1)
    return head + "\n".join(k.decl + k.lines) + "\n    return sets, [p0, p1, p2]\n"


def main():
    rs, consts = rules()
    per = -(-len(rs) // PARTS)
    emit([(os.path.join(ROOT, "evm", "vyper", f"rules_part{k + 1}.vy"),
           part(k, rs[k * per:(k + 1) * per], consts, k * per)) for k in range(PARTS)])


if __name__ == "__main__":
    main()
