# NONOS Operating System (AGPL-3.0-or-later)
"""The T1 verifier's FRI checks in Yul, a measurement beside evm/vyper/t1_fri.vy:
the same layers, folds and last layer, read from calldata. The fold's inverse
DFT is the radix-2 network of ci/vyq_fold.py, its values in memory slots at
constant offsets, clear of Yul's stack limit.

    python3 ci/gen_yul_fri.py [--check]

Writes evm/src/T1Fri.sol; with --check, exits 1 if it differs."""

import os

import vyq_fold
from vyq import S3, SINV, TBL
from vygen import P, ROOT, emit
from yul_fri import HEAD

OUT = os.path.join(ROOT, "evm", "src", "T1Fri.sol")


TBL0, BUF, PX = 0x1000, 0x2800, "0xFFFFFFFF00000001"


def m(i):
    return f"mload({BUF + 32 * i})"


def fft(slots, w, fresh, lines):
    """out[j] = sum_k slots[k] w^(jk) on memory slots; returns the outputs."""
    n = len(slots)
    if n == 1:
        return slots
    e = fft(slots[0::2], w * w % P, fresh, lines)
    o = fft(slots[1::2], w * w % P, fresh, lines)
    out = [None] * n
    for j in range(n // 2):
        c = pow(w, j, P)
        t = m(o[j]) if c == 1 else f"mulmod({m(o[j])}, {c}, {PX})"
        a, b = fresh(), fresh()
        lines.append(f"mstore({BUF + 32 * a}, addmod({m(e[j])}, {t}, {PX}))")
        lines.append(f"mstore({BUF + 32 * b}, addmod({m(e[j])}, sub({PX}, {t}), {PX}))")
        out[j], out[j + n // 2] = a, b
    return out


def fold():
    """Yul folding slots 0..23 (value k, coordinate c at 3k + c) with r into e."""
    n = [24]

    def fresh():
        n[0] += 1
        return n[0] - 1
    lines, g = [], []
    for c in range(3):
        g.append(fft([3 * k + c for k in range(8)], vyq_fold.ZETA_INV, fresh, lines))
    lines += [f"e{c} := {m(g[c][7])}" for c in range(3)]
    for j in reversed(range(7)):
        lines.append("e0, e1, e2 := mul3(e0, e1, e2, r0, r1, r2)")
        lines += [f"e{c} := addmod(e{c}, {m(g[c][j])}, {PX})" for c in range(3)]
    lines += [f"e{c} := mulmod(e{c}, {vyq_fold.INV8}, {PX})" for c in range(3)]
    return lines, n[0]


def text():
    vyq_fold.check()
    body, slots = fold()
    pad = " " * 20
    tbl = "\n".join(f"            mstore({TBL0 + 32 * i}, {v})" for i, v in enumerate(TBL))
    last = BUF + 32 * slots
    # Calldata: selector, the proof's pointer, then offs (135), pos (26),
    # es (78) and betas (9) in place.
    offs, pos, es, betas = 36, 36 + 32 * 135, 36 + 32 * 161, 36 + 32 * 239
    return HEAD.substitute(offs=offs, pos=pos, es=es, betas=betas, tbl=tbl, tbl0=hex(TBL0), buf=hex(BUF), lastp=hex(last), h0=last + 672,
                           h1=last + 704, h2=last + 736, s3=S3, sinv0=SINV[0], sinv1=SINV[1],
                           sinv2=SINV[2], fold="\n".join(pad + ln for ln in body))


if __name__ == "__main__":
    emit([(OUT, text())])
