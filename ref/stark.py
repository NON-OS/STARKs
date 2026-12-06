# NONOS Operating System (AGPL-3.0-or-later)
"""The format 8 verifier (stark8/src/stark/verify.rs), written from the
protocol: replay the transcript, check the composition identity at z, run
FRI, and tie each query's FRI value to the committed rows by DEEP."""

import fri
import merkle
from field import (GENERATOR as SHIFT, P, add3, base, inv, inv3, mul3, pow3,
                   root_of_unity, scale3, sub3)
from keccak import keccak256
from transcript import Transcript, be64


def domains(air, p):
    """The shape format 8 gives `air` under `p` (the set and its caps), or
    None beyond the caps."""
    lr, md, q = air.log_rows, air.max_degree, p["queries"]
    n, zk = 1 << lr, 2 * q + 2
    stride = n - (q + 1)
    caps = (1 <= lr <= p["max_log_rows"] and lr + p["log_blowup"] <= p["max_log_domain"]
            and 1 <= md <= p["max_degree"]
            and air.constraints + len(air.boundaries()) <= p["max_constraints"])
    if not caps or stride <= 0 or n < zk + 2:
        return None
    if any(len(c) & (len(c) - 1) or len(c) > n for c in air.periodic()):
        return None
    if any(r > n - zk - 1 or c >= air.width for c, r, _ in air.boundaries()):
        return None
    deg = max(md * (n - 1) + zk + 1 - n, n - 2)
    log_l = lr + p["log_blowup"]
    log_d = log_l - p["log_blowup"]
    folds = min(-(-max(log_d - p["final_log"], 0) // 3), log_d // 3)
    return {"n": n, "zk": zk, "stride": stride, "chunks": -(-(deg + 1) // stride),
            "log_l": log_l, "folds": folds, "last": 1 << (log_d - 3 * folds)}


def start(air, p):
    t = Transcript(b"NONOS-STARK8")
    keys = ("log_blowup", "queries", "query_grind", "commit_grind", "deep_grind",
            "final_log", "log_arity")
    t.absorb(b"".join(p[k].to_bytes(4, "big") for k in keys))
    t.absorb(b"".join(be64(v) for v in (air.width, air.log_rows, air.max_degree,
                                        air.constraints)))
    t.absorb(air.statement())
    t.absorb(keccak256(b"".join(be64(len(c)) + b"".join(be64(v) for v in c)
                                for c in air.periodic())))
    return t


def periodic_at(cols, x, n):
    """Each column, the polynomial of degree below len taking its values on
    <w_len>, at x^(n/len)."""
    out = []
    for c in cols:
        m = len(c)
        w_inv = inv(root_of_unity(m.bit_length() - 1))
        coeffs = [sum(v * pow(w_inv, i * k, P) for k, v in enumerate(c)) * inv(m) % P
                  for i in range(m)]
        y, acc = pow3(x, n // m), (0, 0, 0)
        for a in reversed(coeffs):
            acc = add3(mul3(acc, y), base(a))
        out.append(acc)
    return out


def verify(air, pr, p, rec=lambda name, v: None):
    """None on acceptance, else the refusal's name. `rec` sees every
    challenge drawn, in order (the known answers of spec/attest8/*/kat.txt)."""
    d = domains(air, p)
    if d is None:
        return "shape"
    n, w, g = d["n"], air.width, root_of_unity(air.log_rows)
    t = start(air, p)
    t.absorb(pr["trace_root"])
    bounds = air.boundaries()
    a1, alpha = t.draw_fp3(), [(1, 0, 0)]
    rec("alpha", a1)
    for _ in range(air.constraints + len(bounds) - 1):
        alpha.append(mul3(alpha[-1], a1))
    t.absorb(pr["comp_root"])
    while True:
        z = t.draw_fp3()
        if (pow3(z, n) != (1, 0, 0)
                and pow3(scale3(z, inv(SHIFT)), 1 << d["log_l"]) != (1, 0, 0)):
            break
    rec("z", z)
    gz = scale3(z, g)
    c = air.eval(pr["trace_z"], pr["trace_gz"], periodic_at(air.periodic(), z, n))
    exempt = range(n - d["zk"] - 1, n)
    zg = (1, 0, 0)
    for i in exempt:
        zg = mul3(zg, sub3(z, base(pow(g, i, P))))
    tf = mul3(zg, inv3(sub3(pow3(z, n), (1, 0, 0))))
    h = (0, 0, 0)
    for ci, ai in zip(c, alpha):
        h = add3(h, mul3(mul3(ai, ci), tf))
    for (col, row, val), ai in zip(bounds, alpha[air.constraints:]):
        num = sub3(pr["trace_z"][col], base(val))
        h = add3(h, mul3(mul3(ai, num), inv3(sub3(z, base(pow(g, row, P))))))
    zs, acc = pow3(z, d["stride"]), (0, 0, 0)
    for v in reversed(pr["comp_z"]):
        acc = add3(mul3(acc, zs), v)
    if h != acc:
        return "out of domain"
    for xs in (pr["trace_z"], pr["trace_gz"], pr["comp_z"]):
        t.absorb_fp3(xs)
    if not t.check_grind(pr["deep_nonce"], p["deep_grind"]):
        return "grind"
    gammas = [t.draw_fp3() for _ in range(2 * w + d["chunks"])]
    for x in gammas:
        rec("gamma", x)
    try:
        layer0 = fri.verify(pr, SHIFT, d["log_l"], d["folds"], p["queries"],
                            p["commit_grind"], p["query_grind"], p["log_arity"], t, rec)
    except ValueError as e:
        return str(e)
    m, ln = 1 << (d["log_l"] - 3), d["log_l"]
    for (pos, vals), q in zip(layer0, pr["queries"]):
        for name, root in (("trace", pr["trace_root"]), ("comp", pr["comp_root"])):
            salt, row, path = q[name]
            if not merkle.verify(root, pos, merkle.leaf(salt, row), path, ln, p["log_arity"]):
                return "path"
        x = base(SHIFT * pow(root_of_unity(ln), pos, P))
        tr, cr = q["trace"][1], q["comp"][1]
        a = b = (0, 0, 0)
        for i in range(w):
            a = add3(a, mul3(gammas[i], sub3(base(tr[i]), pr["trace_z"][i])))
            b = add3(b, mul3(gammas[w + i], sub3(base(tr[i]), pr["trace_gz"][i])))
        for j in range(d["chunks"]):
            hj = tuple(cr[3 * j:3 * j + 3])
            a = add3(a, mul3(gammas[2 * w + j], sub3(hj, pr["comp_z"][j])))
        dx = add3(add3(mul3(a, inv3(sub3(x, z))), mul3(b, inv3(sub3(x, gz)))),
                  tuple(cr[-3:]))
        if dx != vals[pos // m]:
            return "deep"
    return None
