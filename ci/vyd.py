# NONOS Operating System (AGPL-3.0-or-later)
"""The heads of the divisor contracts ci/gen_vyper_divisors.py writes."""

INV_HEAD = '''# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The inverses of the transfer composition's divisors at z, {h} of 2
@notice Written by ci/gen_vyper_divisors.py from transfer_rules.vy. The
        divisors are z^n - 1, z - 1, then Z_S(z) for each row set; this
        contract inverts divisors {lo} to {hi} in one batch.
        z must be canonical with z^n != 1, which the caller checks: f3 is
        unchecked.
"""

import f3

P: constant(uint256) = 18446744069414584321


@external
@view
def inverses(z: uint256[3]) -> uint256[{w}]:
    z0: uint256 = z[0]
    z1: uint256 = z[1]
    z2: uint256 = z[2]
    n0: uint256 = z0
    n1: uint256 = z1
    n2: uint256 = z2
    for _: uint256 in range({logn}):
        n0, n1, n2 = f3.mul3(n0, n1, n2, n0, n1, n2)
    r0: uint256 = 1
    r1: uint256 = 0
    r2: uint256 = 0
    e0: uint256 = 0
    e1: uint256 = 0
    e2: uint256 = 0
'''
HEAD = '''# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The transfer composition at z, assembled (generated)
@notice Written by ci/gen_vyper_divisors.py. H(z) from the transitions'
        batch acc, the row sets' sums, the power of alpha after them, the
        boundary column's claim tz[50] and the inverses divisors_inv1.vy
        and divisors_inv2.vy give: acc Z_exempt(z) / (z^n -
        1), each set's sum over Z_S(z), alpha^k tz[50] / (z - 1). Inputs
        must be canonical: f3 is unchecked.
"""

import f3

P: constant(uint256) = 18446744069414584321
G: constant(uint256) = {g}


@external
@view
def rest(z: uint256[3], tz: uint256[153], acc: uint256[3], sets: uint256[{s3}], pw: uint256[3], inv1: uint256[{h}], inv2: uint256[{h2}]) -> uint256[3]:
    # Z_exempt(z) over the last {e} rows, the points g^i by a running product.
    h0: uint256 = acc[0]
    h1: uint256 = acc[1]
    h2: uint256 = acc[2]
    gi: uint256 = {g0}
    for _: uint256 in range({e}):
        h0, h1, h2 = f3.mul3(h0, h1, h2, unsafe_sub(unsafe_add(z[0], P), gi) % P, z[1], z[2])
        gi = unsafe_mul(gi, G) % P
    h0, h1, h2 = f3.mul3(h0, h1, h2, inv1[0], inv1[1], inv1[2])
    # Bound: at most {count} values below p summed: below 2^70.
    u0: uint256 = 0
    u1: uint256 = 0
    u2: uint256 = 0
'''
