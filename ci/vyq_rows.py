# NONOS Operating System (AGPL-3.0-or-later)
"""t1_rows.vy's body: per query, the trace row's sums against the gammas of z
and of gz, the composition chunks' against theirs, and its last column."""

from vyq import K, Q, W

ROWS_HEAD = f'''

@external
@view
def rows(proof: Bytes[70000], offs: uint256[130], gammas: uint256[330]) -> uint256[{9 * Q}]:
    out: uint256[{9 * Q}] = empty(uint256[{9 * Q}])
    u: uint256[3] = empty(uint256[3])
    for k: uint256 in range({Q}):
'''

def body():
    """Per query: the trace row's sums against the gammas, the composition
    row's chunks, its last column."""
    out, pad = [], "        "
    out += [f"{pad}x{c}: uint256 = 0" for c in range(3)] + [f"{pad}y{c}: uint256 = 0" for c in range(3)]
    out.append(f"{pad}o: uint256 = offs[k]")
    out.append(f"{pad}# Bound: {W} products below 2^128 each: sums below 2^134.")
    for q in range(-(-W // 4)):
        out.append(f"{pad}w{q}: uint256 = convert(extract32(proof, o + {16 + 32 * q}), uint256)")
        for r in range(4):
            i = 4 * q + r
            if i >= W:
                break
            out.append(f"{pad}v{i}: uint256 = (w{q} >> {192 - 64 * r}) & M")
            out.append(f"{pad}assert v{i} < P, \"canonical\"")
            out += [f"{pad}x{c} = unsafe_add(x{c}, unsafe_mul(gammas[{3 * i + c}], v{i}))" for c in range(3)]
            out += [f"{pad}y{c} = unsafe_add(y{c}, unsafe_mul(gammas[{3 * (W + i) + c}], v{i}))" for c in range(3)]
    out.append(f"{pad}o = offs[{Q} + k]")
    for q in range(7):
        out.append(f"{pad}h{q}: uint256 = convert(extract32(proof, o + {16 + 32 * q}), uint256)")
        for r in range(4):
            i = 4 * q + r
            if i >= 3 * K + 3:
                break
            out.append(f"{pad}c{i}: uint256 = (h{q} >> {192 - 64 * r}) & M")
            out.append(f"{pad}assert c{i} < P, \"canonical\"")
    out += [f"{pad}x{c} = x{c} % P" for c in range(3)]
    for j in range(K):
        g = ", ".join(f"gammas[{3 * (2 * W + j) + c}]" for c in range(3))
        out.append(f"{pad}u[0], u[1], u[2] = f3.mul3({g}, c{3 * j}, c{3 * j + 1}, c{3 * j + 2})")
        out += [f"{pad}x{c} = unsafe_add(x{c}, u[{c}])" for c in range(3)]
    for c in range(3):
        out.append(f"{pad}out[9 * k + {c}] = x{c} % P")
        out.append(f"{pad}out[9 * k + {3 + c}] = y{c} % P")
        out.append(f"{pad}out[9 * k + {6 + c}] = c{3 * K + c}")
    return out + ["    return out"]
