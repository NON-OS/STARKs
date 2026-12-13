# NONOS Operating System (AGPL-3.0-or-later)
"""Reading a format 8 proof, version 2, compact (stark8/src/wire/compact.rs):
the head as version 1 with digests of `dig` bytes, then per tree (trace,
composition, each FRI layer) each distinct opened leaf once, ascending by
index (salt, values), and the tree's multiproof. The positions come from
replaying the head's transcript; the per-query paths are rebuilt from the
multiproofs (stark8/src/multiproof), and the result is what wire.decode
gives for version 1, for stark.verify to check unchanged."""

import merkle
from field import GENERATOR as SHIFT, inv, pow3, scale3
from shape import domains, start
from wire import MAGIC, Reader

COMPACT = 2


def head(r, s, dig):
    """Magic, version, and everything before the openings."""
    if r.take(4) != MAGIC or r.take(1)[0] != COMPACT:
        raise ValueError("header")
    d = lambda: r.take(dig) + bytes(max(0, 32 - dig))  # noqa: E731
    w, k = s["width"], s["chunks"]
    pr = {"trace_root": d(), "comp_root": d(),
          "trace_z": r.fp3s(w), "trace_gz": r.fp3s(w), "comp_z": r.fp3s(k),
          "deep_nonce": r.u64()}
    pr["fri_roots"] = [d() for _ in range(s["folds"])]
    pr["commit_nonces"] = [r.u64() for _ in range(s["folds"])]
    pr["last"] = r.fp3s(s["last"])
    pr["query_nonce"] = r.u64()
    return pr


def positions(air, p, pr, s):
    """Layer 0's query positions, as the verifier's transcript draws them."""
    dm = domains(air, p)
    t = start(air, p)
    t.absorb(pr["trace_root"])
    t.draw_fp3()
    t.absorb(pr["comp_root"])
    while True:
        z = t.draw_fp3()
        if pow3(z, dm["n"]) != (1, 0, 0) and pow3(scale3(z, inv(SHIFT)), 1 << s["log_l"]) != (1, 0, 0):
            break
    for xs in (pr["trace_z"], pr["trace_gz"], pr["comp_z"]):
        t.absorb_fp3(xs)
    t.check_grind(pr["deep_nonce"], p["deep_grind"])
    for _ in range(2 * s["width"] + s["chunks"]):
        t.draw_fp3()
    for root, nonce in zip(pr["fri_roots"], pr["commit_nonces"]):
        t.absorb(root)
        t.check_grind(nonce, p["commit_grind"])
        t.draw_fp3()
    t.absorb_fp3(pr["last"])
    t.check_grind(pr["query_nonce"], p["query_grind"])
    return [t.draw_index(s["log_l"]) for _ in range(s["queries"])]


def expand(leaves, proof, log_n, dig):
    """Each leaf's full path from the multiproof; ValueError on too few or
    too many digests. `leaves` are (index, digest), distinct and ascending."""
    sibs, known, rest = [], list(leaves), list(proof)
    for _ in range(log_n):
        up, here, k = [], {}, 0
        while k < len(known):
            i, h = known[k]
            if k + 1 < len(known) and known[k + 1][0] == i ^ 1:
                s = known[k + 1][1]
                here[i ^ 1] = h
                k += 2
            else:
                if not rest:
                    raise ValueError("multiproof short")
                s = rest.pop(0)
                k += 1
            here[i] = s
            up.append((i >> 1, merkle.node([h, s] if i & 1 == 0 else [s, h], dig)))
        sibs.append(here)
        known = up
    if rest:
        raise ValueError("multiproof long")
    return {j: [sibs[l][j >> l] for l in range(log_n)] for j, _ in leaves}


def decode(data, air, p, s, dig):
    r = Reader(data)
    pr = head(r, s, dig)
    pos = positions(air, p, pr, s)
    ln, trees = s["log_l"], []
    depths = [ln, ln] + [ln - 3 * (l + 1) for l in range(s["folds"])]
    widths = [s["width"], 3 * s["chunks"] + 3] + [24] * s["folds"]
    for depth, width in zip(depths, widths):
        idx = [q & ((1 << depth) - 1) for q in pos]
        opened = {}
        for i in sorted(set(idx)):
            salt, vals = r.fps(2), r.fps(width)
            opened[i] = (salt, vals, merkle.leaf(salt, vals, dig))
        n = multiproof_len(sorted(opened), depth)
        proof = [r.take(dig) + bytes(max(0, 32 - dig)) for _ in range(n)]
        paths = expand([(i, opened[i][2]) for i in sorted(opened)], proof, depth, dig)
        trees.append((idx, opened, paths))
    if r.at != len(data):
        raise ValueError("long")
    pr["queries"] = []
    def row(t, k):
        idx, opened, paths = trees[t]
        i = idx[k]
        return opened[i][0], opened[i][1], paths[i]

    for k in range(s["queries"]):
        q = {"trace": row(0, k), "comp": row(1, k), "fri": []}
        for t in range(2, 2 + s["folds"]):
            salt, v, path = row(t, k)
            q["fri"].append((salt, [tuple(v[3 * j:3 * j + 3]) for j in range(8)], path))
        pr["queries"].append(q)
    return pr


def multiproof_len(idx, log_n):
    known, n = sorted(set(idx)), 0
    for _ in range(log_n):
        before = len(known)
        known = sorted(set(i >> 1 for i in known))
        n += 2 * len(known) - before
    return n
