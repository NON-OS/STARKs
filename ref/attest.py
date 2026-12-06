# NONOS Operating System (AGPL-3.0-or-later)
"""The format 8 attestation AIR (air8/src/attest), from its specification.

Columns: eight Poseidon lanes, four sibling lanes, a direction bit b. Row
32c + r holds the state before round r of compression c. With y the round of
the row's state under round constants rc_r and L the load selector (1 on
r = 31):

    lanes 0..4:  next_i = y_i + L b (s_i - y_i)
    lanes 4..8:  next_i = y_i + L (s_{i-4} + b (y_{i-4} - s_{i-4}) - y_i)
    every row:   b (b - 1) = 0

Boundaries: row 0 is the leaf preimage [NONOSLV3, d0..d3, kind, 0, 0], the
bit of the last slot load is 0, and the root row's lanes 0..3 are R."""

import os

from field import P, add3, base, mul3, sub3

WIDTH, ROUNDS, DEPTH, LOG_ROWS = 8, 32, 8, 9
SIB, BIT = WIDTH, WIDTH + 4
LEAF_DOMAIN = 0x4E4F4E4F534C5633
ROOT_ROW = (1 + DEPTH) * ROUNDS
KINDS = (0, 1, 3)


def constants(path=None):
    path = path or os.path.join(os.path.dirname(__file__), "..", "spec", "attest8",
                                "poseidon.txt")
    mds = [[0] * WIDTH for _ in range(WIDTH)]
    rc = [[0] * WIDTH for _ in range(ROUNDS)]
    for line in open(path):
        kind, a, b, v = line.split()
        (mds if kind == "mds" else rc)[int(a)][int(b)] = int(v)
    return mds, rc


class AttestAir:
    width, log_rows, max_degree, constraints = WIDTH + 5, LOG_ROWS, 9, WIDTH + 1

    def __init__(self, words, consts=None):
        """`words`: R (4), D (4), kind; None if out of range."""
        if len(words) != 9 or any(w >= P for w in words) or words[8] not in KINDS:
            raise ValueError("words")
        self.words = list(words)
        self.mds, self.rc = consts or constants()

    def round(self, s, rc):
        sb = [mul3(mul3(mul3(x, x), mul3(x, x)), mul3(mul3(x, x), x)) for x in s]
        out = []
        for j in range(WIDTH):
            acc = rc[j]
            for i in range(WIDTH):
                acc = add3(acc, mul3(base(self.mds[j][i]), sb[i]))
            out.append(acc)
        return out

    def eval(self, cur, nxt, per):
        rc, load = per[:WIDTH], per[WIDTH]
        y, b = self.round(cur[:WIDTH], rc), cur[BIT]
        out = [None] * (WIDTH + 1)
        for i in range(4):
            s = cur[SIB + i]
            out[i] = sub3(sub3(nxt[i], y[i]), mul3(mul3(load, b), sub3(s, y[i])))
            inner = sub3(add3(s, mul3(b, sub3(y[i], s))), y[4 + i])
            out[4 + i] = sub3(sub3(nxt[4 + i], y[4 + i]), mul3(load, inner))
        out[WIDTH] = mul3(b, sub3(b, (1, 0, 0)))
        return out

    def periodic(self):
        cols = [[self.rc[r][j] for r in range(ROUNDS)] for j in range(WIDTH)]
        return cols + [[1 if r == ROUNDS - 1 else 0 for r in range(ROUNDS)]]

    def boundaries(self):
        w = self.words
        row0 = [LEAF_DOMAIN, w[4], w[5], w[6], w[7], w[8], 0, 0]
        b = [(c, 0, v) for c, v in enumerate(row0)]
        b.append((BIT, ROOT_ROW - 1, 0))
        return b + [(i, ROOT_ROW, w[i]) for i in range(4)]

    def statement(self):
        return b"NONOS-ATTEST-8" + b"".join(x.to_bytes(8, "big") for x in self.words)
