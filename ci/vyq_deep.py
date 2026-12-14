# NONOS Operating System (AGPL-3.0-or-later)
"""t1_deep.vy's body: the claims canonical and their sums against the gammas,
each query's denominators x - z and x - gz inverted in one batch, and its
DEEP value."""

from vyq import GAMMAS, HEAD, K, PAIRS, Q, TBL, W

# Where the gammas at gz start: after delta when the set pairs them, else
# the gammas at z serve both points; delta sits after the chunks.
GZ = W + K + 1 if PAIRS else 0
DELTA = W + K

DEEP_HEAD = f'''

@external
@view
def deep(proof: Bytes[{HEAD}], pos: uint256[{Q}], z: uint256[3], gammas: uint256[{3 * GAMMAS}], rows: uint256[{9 * Q}]) -> (uint256[{3 * Q}], uint256[{3 * W}], uint256[{3 * W}]):
    tbl: uint256[{len(TBL)}] = TBL
    # Bound, here and below: every index below 2^16, every value below p;
    # a sum of at most 110 values below p, or a product of two, never
    # overflows unchecked.
    # The claims canonical; A = sum gamma_i tz_i + sum gamma_(w+j) cz_j and
    # B = sum gamma_({GZ}+i) tgz_i (docs/01, section 1.4).
    a0: uint256 = 0
    a1: uint256 = 0
    a2: uint256 = 0
    b0: uint256 = 0
    b1: uint256 = 0
    b2: uint256 = 0
    u0: uint256 = 0
    u1: uint256 = 0
    u2: uint256 = 0
    tz: uint256[{3 * W}] = empty(uint256[{3 * W}])
    tgz: uint256[{3 * W}] = empty(uint256[{3 * W}])
    for i: uint256 in range({2 * W + K}):
        t: uint256 = convert(extract32(proof, unsafe_add(C.AT_TRACE_Z, unsafe_mul(24, i))), uint256)
        c0: uint256 = t >> 192
        c1: uint256 = (t >> 128) & M
        c2: uint256 = (t >> 64) & M
        assert c0 < P and c1 < P and c2 < P, "canonical"
        j: uint256 = unsafe_mul(3, i)
        # The gamma of a claim: that of the column at z, its own at gz, then that of the chunk.
        g: uint256 = j
        if i >= {2 * W}:
            g = unsafe_mul(3, unsafe_sub(i, {W}))
        elif i >= {W}:
            g = unsafe_mul(3, unsafe_add(unsafe_sub(i, {W}), {GZ}))
        # gamma times the claim, inline and unreduced: each coordinate below
        # 2^131, and the 110 of them below 2^138.
        g0: uint256 = gammas[g]
        g1: uint256 = gammas[unsafe_add(g, 1)]
        g2: uint256 = gammas[unsafe_add(g, 2)]
        u0 = unsafe_add(unsafe_mul(g0, c0), unsafe_mul(2, unsafe_add(unsafe_mul(g1, c2), unsafe_mul(g2, c1))))
        u1 = unsafe_add(unsafe_add(unsafe_mul(g0, c1), unsafe_mul(g1, c0)), unsafe_mul(2, unsafe_mul(g2, c2)))
        u2 = unsafe_add(unsafe_add(unsafe_mul(g0, c2), unsafe_mul(g1, c1)), unsafe_mul(g2, c0))
        if i < {W}:
            tz[j] = c0
            tz[unsafe_add(j, 1)] = c1
            tz[unsafe_add(j, 2)] = c2
        elif i < {2 * W}:
            tgz[unsafe_sub(j, {3 * W})] = c0
            tgz[unsafe_sub(j, {3 * W - 1})] = c1
            tgz[unsafe_sub(j, {3 * W - 2})] = c2
        if i < {W} or i >= {2 * W}:
            a0 = unsafe_add(a0, u0)
            a1 = unsafe_add(a1, u1)
            a2 = unsafe_add(a2, u2)
        else:
            b0 = unsafe_add(b0, u0)
            b1 = unsafe_add(b1, u1)
            b2 = unsafe_add(b2, u2)
    a0 = a0 % P
    a1 = a1 % P
    a2 = a2 % P
    b0 = b0 % P
    b1 = b1 % P
    b2 = b2 % P
    # 1 / (x - y) for y = z and gz is adj(x - y) / N(x - y): with d = x - y0,
    # adj = (d^2 - 2 y1 y2, 2 y2^2 + d y1, y1^2 + d y2) and N = d adj0 - 2 (y1
    # adj2 + y2 adj1), nonzero as y is off the domain. The norms invert in
    # one batch over F_p.
    ys: uint256[6] = [z[0], z[1], z[2], unsafe_mul(z[0], G_TRACE) % P, unsafe_mul(z[1], G_TRACE) % P, unsafe_mul(z[2], G_TRACE) % P]
    ns: uint256[{2 * Q}] = empty(uint256[{2 * Q}])
    cs: uint256[{6 * Q}] = empty(uint256[{6 * Q}])
    pre: uint256[{2 * Q}] = empty(uint256[{2 * Q}])
    run: uint256 = 1
    for k: uint256 in range({Q}):
        p: uint256 = pos[k]
        x: uint256 = unsafe_mul(unsafe_mul(unsafe_mul(SHIFT, tbl[p & 63]) % P, tbl[unsafe_add(64, (p >> 6) & 63)]) % P, tbl[unsafe_add(128, p >> 12)]) % P
        for h: uint256 in range(2):
            y0: uint256 = ys[unsafe_mul(3, h)]
            y1: uint256 = ys[unsafe_add(unsafe_mul(3, h), 1)]
            y2: uint256 = ys[unsafe_add(unsafe_mul(3, h), 2)]
            d: uint256 = unsafe_sub(unsafe_add(x, P), y0) % P
            e0: uint256 = unsafe_sub(unsafe_add(unsafe_mul(d, d) % P, P), unsafe_mul(2, unsafe_mul(y1, y2) % P) % P) % P
            e1: uint256 = unsafe_add(unsafe_mul(2, unsafe_mul(y2, y2) % P), unsafe_mul(d, y1)) % P
            e2: uint256 = unsafe_add(unsafe_mul(y1, y1) % P, unsafe_mul(d, y2)) % P
            n: uint256 = unsafe_sub(unsafe_add(unsafe_mul(d, e0) % P, P), unsafe_mul(2, unsafe_add(unsafe_mul(y1, e2), unsafe_mul(y2, e1)) % P) % P) % P
            i: uint256 = unsafe_add(unsafe_mul(2, k), h)
            ns[i] = n
            pre[i] = run
            run = unsafe_mul(run, n) % P
            cs[unsafe_mul(3, i)] = e0
            cs[unsafe_add(unsafe_mul(3, i), 1)] = e1
            cs[unsafe_add(unsafe_mul(3, i), 2)] = e2
'''

TAIL = f'''    inv: uint256 = f3.pow_p(run, P - 2)
    for j: uint256 in range({2 * Q}):
        i: uint256 = unsafe_sub({2 * Q - 1}, j)
        n: uint256 = ns[i]
        ns[i] = unsafe_mul(pre[i], inv) % P
        inv = unsafe_mul(inv, n) % P
    es: uint256[{3 * Q}] = empty(uint256[{3 * Q}])
    for k: uint256 in range({Q}):
        # DEEP: (S_z - A) / (x - z) + delta (S_gz - B) / (x - gz) + R,
        # layer 0's value at the query.
        r: uint256 = unsafe_mul(9, k)
        c: uint256 = unsafe_mul(6, k)
        n1: uint256 = ns[unsafe_mul(2, k)]
        n2: uint256 = ns[unsafe_add(unsafe_mul(2, k), 1)]
        e0: uint256 = 0
        e1: uint256 = 0
        e2: uint256 = 0
        e0, e1, e2 = f3.mul3(unsafe_sub(unsafe_add(rows[r], P), a0) % P, unsafe_sub(unsafe_add(rows[unsafe_add(r, 1)], P), a1) % P, unsafe_sub(unsafe_add(rows[unsafe_add(r, 2)], P), a2) % P, unsafe_mul(cs[c], n1) % P, unsafe_mul(cs[unsafe_add(c, 1)], n1) % P, unsafe_mul(cs[unsafe_add(c, 2)], n1) % P)
        u0, u1, u2 = f3.mul3(unsafe_sub(unsafe_add(rows[unsafe_add(r, 3)], P), b0) % P, unsafe_sub(unsafe_add(rows[unsafe_add(r, 4)], P), b1) % P, unsafe_sub(unsafe_add(rows[unsafe_add(r, 5)], P), b2) % P, unsafe_mul(cs[unsafe_add(c, 3)], n2) % P, unsafe_mul(cs[unsafe_add(c, 4)], n2) % P, unsafe_mul(cs[unsafe_add(c, 5)], n2) % P)
        u0, u1, u2 = f3.mul3(u0, u1, u2, gammas[{3 * DELTA}], gammas[{3 * DELTA + 1}], gammas[{3 * DELTA + 2}])
        o: uint256 = unsafe_mul(3, k)
        es[o] = unsafe_add(unsafe_add(e0, u0), rows[unsafe_add(r, 6)]) % P
        es[unsafe_add(o, 1)] = unsafe_add(unsafe_add(e1, u1), rows[unsafe_add(r, 7)]) % P
        es[unsafe_add(o, 2)] = unsafe_add(unsafe_add(e2, u2), rows[unsafe_add(r, 8)]) % P
    return es, tz, tgz
'''
