# NONOS Operating System (AGPL-3.0-or-later)
"""t1_deep.vy's body: the claims canonical and their sums against the gammas,
each query's denominators x - z and x - gz inverted in one batch, and its
DEEP value."""

from vyq import K, Q, W

DEEP_HEAD = f'''

@external
@view
def deep(proof: Bytes[70000], pos: uint256[{Q}], z: uint256[3], gammas: uint256[330], rows: uint256[{9 * Q}]) -> uint256[{3 * Q}]:
    tbl: uint256[192] = TBL
    # The claims canonical; A = sum gamma_i tz_i + sum gamma_(2w+j) cz_j and
    # B = sum gamma_(w+i) tgz_i, each sum below 2^72 before reduction.
    a: uint256[3] = empty(uint256[3])
    b: uint256[3] = empty(uint256[3])
    u: uint256[3] = empty(uint256[3])
    for i: uint256 in range({2 * W + K}):
        at: uint256 = C.AT_TRACE_Z + 24 * i
        t: uint256 = convert(extract32(proof, at), uint256)
        c0: uint256 = t >> 192
        c1: uint256 = (t >> 128) & M
        c2: uint256 = (t >> 64) & M
        assert c0 < P and c1 < P and c2 < P, "canonical"
        u[0], u[1], u[2] = f3.mul3(gammas[3 * i], gammas[3 * i + 1], gammas[3 * i + 2], c0, c1, c2)
        if i < {W} or i >= {2 * W}:
            a = [a[0] + u[0], a[1] + u[1], a[2] + u[2]]
        else:
            b = [b[0] + u[0], b[1] + u[1], b[2] + u[2]]
    a = [a[0] % P, a[1] % P, a[2] % P]
    b = [b[0] % P, b[1] % P, b[2] % P]
    gz: uint256[3] = [z[0] * G12 % P, z[1] * G12 % P, z[2] * G12 % P]
    den: uint256[{12 * Q}] = empty(uint256[{12 * Q}])
    av: uint256[{3 * Q}] = empty(uint256[{3 * Q}])
    bv: uint256[{3 * Q}] = empty(uint256[{3 * Q}])
    rv: uint256[{3 * Q}] = empty(uint256[{3 * Q}])
    for k: uint256 in range({Q}):
        p: uint256 = pos[k]
        x: uint256 = SHIFT * tbl[p & 63] % P * tbl[64 + ((p >> 6) & 63)] % P * tbl[128 + (p >> 12)] % P
        den[6 * k] = (x + P - z[0]) % P
        den[6 * k + 1] = (P - z[1]) % P
        den[6 * k + 2] = (P - z[2]) % P
        den[6 * k + 3] = (x + P - gz[0]) % P
        den[6 * k + 4] = (P - gz[1]) % P
        den[6 * k + 5] = (P - gz[2]) % P
        for c: uint256 in range(3):
            av[3 * k + c] = unsafe_sub(unsafe_add(rows[9 * k + c], P), a[c]) % P
            bv[3 * k + c] = unsafe_sub(unsafe_add(rows[9 * k + 3 + c], P), b[c]) % P
            rv[3 * k + c] = rows[9 * k + 6 + c]
'''



TAIL = f'''    # 1 / (x - z) and 1 / (x - gz) for every query, in one batch.
    pre: uint256[{12 * Q}] = empty(uint256[{12 * Q}])
    r0: uint256 = 1
    r1: uint256 = 0
    r2: uint256 = 0
    for i: uint256 in range({2 * Q}):
        pre[3 * i] = r0
        pre[3 * i + 1] = r1
        pre[3 * i + 2] = r2
        r0, r1, r2 = f3.mul3(r0, r1, r2, den[3 * i], den[3 * i + 1], den[3 * i + 2])
    r0, r1, r2 = f3.inv3(r0, r1, r2)
    for j: uint256 in range({2 * Q}):
        i: uint256 = {2 * Q - 1} - j
        d0: uint256 = den[3 * i]
        d1: uint256 = den[3 * i + 1]
        d2: uint256 = den[3 * i + 2]
        den[3 * i], den[3 * i + 1], den[3 * i + 2] = f3.mul3(pre[3 * i], pre[3 * i + 1], pre[3 * i + 2], r0, r1, r2)
        r0, r1, r2 = f3.mul3(r0, r1, r2, d0, d1, d2)
    es: uint256[{3 * Q}] = empty(uint256[{3 * Q}])
    for k: uint256 in range({Q}):
        # DEEP: a / (x - z) + b / (x - gz) + R, layer 0's value at the query.
        e0: uint256 = 0
        e1: uint256 = 0
        e2: uint256 = 0
        e0, e1, e2 = f3.mul3(av[3 * k], av[3 * k + 1], av[3 * k + 2], den[6 * k], den[6 * k + 1], den[6 * k + 2])
        u[0], u[1], u[2] = f3.mul3(bv[3 * k], bv[3 * k + 1], bv[3 * k + 2], den[6 * k + 3], den[6 * k + 4], den[6 * k + 5])
        e0 = (e0 + u[0] + rv[3 * k]) % P
        e1 = (e1 + u[1] + rv[3 * k + 1]) % P
        e2 = (e2 + u[2] + rv[3 * k + 2]) % P
        es[3 * k] = e0
        es[3 * k + 1] = e1
        es[3 * k + 2] = e2
    return es
'''
