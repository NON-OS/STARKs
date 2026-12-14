# NONOS Operating System (AGPL-3.0-or-later)
"""The format 8 verifier (stark8/src/stark/verify.rs), written from the
protocol: replay the transcript, check the composition identity at z, run
FRI, and tie each query's FRI value to the committed rows by DEEP."""

import fri
import merkle
from field import (GENERATOR as SHIFT, P, add3, base, inv, inv3, mul3, pow3,
                   root_of_unity, scale3, sub3)
from shape import domains, row_constraints, row_sets, start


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
    rc = row_constraints(air)
    for _ in range(air.constraints + len(rc) + len(bounds) - 1):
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
    if rc:
        per = periodic_at(air.periodic(), z, n)
        vals = air.eval_rows(pr["trace_z"], pr["trace_gz"], per)
        zs = []
        for st in row_sets(air):
            v = (1, 0, 0)
            for r in st:
                v = mul3(v, sub3(z, base(pow(g, r, P))))
            zs.append(inv3(v))
        for v, k, ai in zip(vals, rc, alpha[air.constraints:]):
            h = add3(h, mul3(mul3(ai, v), zs[k]))
    for (col, row, val), ai in zip(bounds, alpha[air.constraints + len(rc):]):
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
    # gamma for each column at z, gamma'' for each chunk, delta, then, when
    # the set pairs them, gamma' for each column at gz; else gz takes gamma
    # (docs/01-protocol.md, section 1.4).
    gammas = [t.draw_fp3() for _ in range(w + d["chunks"])]
    for x in gammas:
        rec("gamma", x)
    delta = t.draw_fp3()
    rec("delta", delta)
    at_gz = [t.draw_fp3() for _ in range(w)] if p.get("pair_gammas") else gammas[:w]
    for x in at_gz if p.get("pair_gammas") else ():
        rec("gamma", x)
    try:
        layer0 = fri.verify(pr, SHIFT, d["log_l"], d["folds"], p["queries"],
                            p["commit_grind"], p["query_grind"], p["log_arity"], t, rec,
                            p.get("digest_bytes", 32))
    except ValueError as e:
        return str(e)
    m, ln = 1 << (d["log_l"] - 3), d["log_l"]
    for (pos, vals), q in zip(layer0, pr["queries"]):
        for name, root in (("trace", pr["trace_root"]), ("comp", pr["comp_root"])):
            salt, row, path = q[name]
            dig = p.get("digest_bytes", 32)
            if not merkle.verify(root, pos, merkle.leaf(salt, row, dig), path, ln, p["log_arity"], dig):
                return "path"
        x = base(SHIFT * pow(root_of_unity(ln), pos, P))
        tr, cr = q["trace"][1], q["comp"][1]
        a = b = (0, 0, 0)
        for i in range(w):
            a = add3(a, mul3(gammas[i], sub3(base(tr[i]), pr["trace_z"][i])))
            b = add3(b, mul3(at_gz[i], sub3(base(tr[i]), pr["trace_gz"][i])))
        for j in range(d["chunks"]):
            hj = tuple(cr[3 * j:3 * j + 3])
            a = add3(a, mul3(gammas[w + j], sub3(hj, pr["comp_z"][j])))
        dx = add3(add3(mul3(a, inv3(sub3(x, z))), mul3(delta, mul3(b, inv3(sub3(x, gz))))),
                  tuple(cr[-3:]))
        if dx != vals[pos // m]:
            return "deep"
    return None
