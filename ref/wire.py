# NONOS Operating System (AGPL-3.0-or-later)
"""Reading a format 8 proof, version 1 (stark8/src/wire): big-endian, every
count from the shape, every element below p, nothing left over."""

from field import P

MAGIC = b"NOX8"
VERSION = 1


def path_len(depth, log_arity):
    """The digests a path holds at depth d: each level's other siblings."""
    a, n, d = max(log_arity, 1), 0, depth
    while d > 0:
        b = min(a, d)
        n += (1 << b) - 1
        d -= b
    return n


class Reader:
    def __init__(self, data: bytes):
        self.data, self.at = data, 0

    def take(self, n):
        if self.at + n > len(self.data):
            raise ValueError("short")
        out = self.data[self.at:self.at + n]
        self.at += n
        return out

    def u64(self):
        return int.from_bytes(self.take(8), "big")

    def fp(self):
        v = self.u64()
        if v >= P:
            raise ValueError("not canonical")
        return v

    def fps(self, n):
        return [self.fp() for _ in range(n)]

    def fp3s(self, n):
        return [(self.fp(), self.fp(), self.fp()) for _ in range(n)]

    def digests(self, n):
        return [self.take(32) for _ in range(n)]


def decode(data: bytes, s: dict):
    """The proof as a dict, or ValueError. `s` holds width, chunks, queries,
    log_l, folds, last and log_arity."""
    r = Reader(data)
    if r.take(4) != MAGIC or r.take(1)[0] != VERSION:
        raise ValueError("header")
    w, k, ln, a = s["width"], s["chunks"], s["log_l"], s["log_arity"]
    pr = {
        "trace_root": r.take(32), "comp_root": r.take(32),
        "trace_z": r.fp3s(w), "trace_gz": r.fp3s(w), "comp_z": r.fp3s(k),
        "deep_nonce": r.u64(),
    }
    pr["fri_roots"] = r.digests(s["folds"])
    pr["commit_nonces"] = [r.u64() for _ in range(s["folds"])]
    pr["last"] = r.fp3s(s["last"])
    pr["query_nonce"] = r.u64()
    pr["queries"] = []
    for _ in range(s["queries"]):
        q = {}
        for name, n in (("trace", w), ("comp", 3 * k + 3)):
            q[name] = (r.fps(2), r.fps(n), r.digests(path_len(ln, a)))
        q["fri"] = [(r.fps(2), r.fp3s(8), r.digests(path_len(ln - 3 - 3 * l, a)))
                    for l in range(s["folds"])]
        pr["queries"].append(q)
    if r.at != len(data):
        raise ValueError("long")
    return pr
