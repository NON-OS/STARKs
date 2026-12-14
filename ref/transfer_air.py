# NONOS Operating System (AGPL-3.0-or-later)
"""The transfer AIR (air8/src/shield/air.rs) over F_p^3, for the reference
verifier: each lane's Poseidon2 step, registers held, accumulators held off
load rows, bits boolean, a dummy's value zero, the range check's doubling, the two nullifiers apart,
and the row rules of transfer_rules.py."""

import poseidon2 as p2
from field import P, add3, mul3, scale3, sub3
from transfer_layout import (ACC, ASSET, ASSET_BITS, BIT, COLUMNS, DUMMY, LANE, LOG_ROWS, RACC, RBIT,
                             REGISTERS, V, WORDS, WT)
from transfer_inst import instantiate

AMOUNTS = (44, 45, 46, 47)
VALUE_LIMIT = 1 << 61
# The two nullifiers, four words each: equal, one note is spent twice.
NF = 24
ONE, ZERO = (1, 0, 0), (0, 0, 0)


def periodic():
    """p2's twelve columns (period 32), then LAST and HEAD (period 64)."""
    cols = [[0] * 32 for _ in range(8)]
    for r in range(32):
        for j in range(8):
            if 1 <= r <= 4:
                cols[j][r] = p2.EXT0[r - 1][j]
            elif 5 <= r <= 26 and j == 0:
                cols[j][r] = p2.INT[r - 5]
            elif 27 <= r <= 30:
                cols[j][r] = p2.EXT1[r - 27][j]
    cols.append([int(r == 0) for r in range(32)])
    cols.append([int(1 <= r < 5 or 27 <= r < 31) for r in range(32)])
    cols.append([int(5 <= r < 27) for r in range(32)])
    cols.append([int(r == 31) for r in range(32)])
    cols.append([int(r == 63) for r in range(64)])
    cols.append([int(r < 3) for r in range(64)])
    return cols


def m4(x):
    t01, t23 = add3(x[0], x[1]), add3(x[2], x[3])
    t0123 = add3(t01, t23)
    a, b = add3(t0123, x[1]), add3(t0123, x[3])
    return [add3(a, t01), add3(add3(a, x[2]), x[2]), add3(b, t23), add3(add3(b, x[0]), x[0])]


def external(s):
    a, b = m4(s[:4]), m4(s[4:])
    col = [add3(a[i], b[i]) for i in range(4)]
    return [add3(a[i], col[i]) for i in range(4)] + [add3(b[i], col[i]) for i in range(4)]


def internal(s):
    t = ZERO
    for x in s:
        t = add3(t, x)
    return [add3(scale3(x, d), t) for x, d in zip(s, p2.DIAG)]


def sbox(x):
    x2 = mul3(x, x)
    return mul3(mul3(mul3(x2, x2), x2), x)


def step(cur, nxt, per):
    """next (1 - LOAD) - LIN L(x) - EXT E(x) - INT I(x), lane by lane."""
    rc, (lin, ext, inn, load) = per[:8], per[8:12]
    lx = external(cur)
    ex = external([sbox(add3(x, r)) for x, r in zip(cur, rc)])
    ix = internal([sbox(add3(cur[0], rc[0]))] + list(cur[1:]))
    return [sub3(sub3(sub3(mul3(nxt[j], sub3(ONE, load)), mul3(lin, lx[j])), mul3(ext, ex[j])),
                 mul3(inn, ix[j])) for j in range(8)]


def ev(e, cur, nxt):
    k = e[0]
    if k == "c":
        return (e[1] % P, 0, 0)
    if k == "cur":
        return cur[e[1]]
    if k == "next":
        return nxt[e[1]]
    a, b = ev(e[1], cur, nxt), ev(e[2], cur, nxt)
    return add3(a, b) if k == "add" else sub3(a, b) if k == "sub" else mul3(a, b)


class TransferAir:
    width, log_rows, max_degree = COLUMNS, LOG_ROWS, 8
    constraints = 16 + len(REGISTERS) + 4 + 5 + 2 + 3

    def __init__(self, words, log_rows=LOG_ROWS):
        self.log_rows = log_rows
        if len(words) != WORDS or any(w >= P for w in words) \
                or any(words[i] >= VALUE_LIMIT for i in AMOUNTS) \
                or any(words[ASSET + i] >> b for i, b in enumerate(ASSET_BITS)) \
                or words[NF:NF + 4] == words[NF + 4:NF + 8]:
            raise ValueError("words")
        self.words = list(words)
        self.exprs, self.sets, self.which = instantiate(words)

    def periodic(self):
        return periodic()

    def row_sets(self):
        return self.sets

    def row_constraints(self):
        return self.which

    def eval(self, cur, nxt, per):
        out = []
        for at in LANE:
            out += step(cur[at:at + 8], nxt[at:at + 8], per)
        out += [sub3(nxt[c], cur[c]) for c in REGISTERS]
        held = sub3(ONE, per[11])
        out += [mul3(held, sub3(nxt[c], cur[c])) for c in (ACC[0], WT[0], ACC[1], WT[1])]
        out += [mul3(cur[c], sub3(cur[c], ONE)) for c in (BIT[0], BIT[1], DUMMY[0], DUMMY[1], RBIT)]
        out += [mul3(cur[DUMMY[0]], cur[V]), mul3(cur[DUMMY[1]], cur[V + 1])]
        last, head, two = per[12], per[13], add3(cur[RACC], cur[RACC])
        out.append(mul3(sub3(ONE, last), sub3(sub3(nxt[RACC], two), nxt[RBIT])))
        out.append(mul3(last, sub3(nxt[RACC], nxt[RBIT])))
        out.append(mul3(head, cur[RBIT]))
        return out

    def eval_rows(self, cur, nxt, per):
        return [ev(e, cur, nxt) for e in self.exprs]

    def boundaries(self):
        return [(RACC, 0, 0)]

    def statement(self):
        return b"NONOS-TRANSFER-8-V4" + b"".join(w.to_bytes(8, "big") for w in self.words)
