# NONOS Operating System (AGPL-3.0-or-later)
"""t1_rows.vy's body: per query, the trace row's sums against the gammas of z
and of gz, the composition chunks' against theirs, and its last column."""

from vyq import FIRST, K, OFFS, Q, REGION, W

ROWS_HEAD = f'''

@external
@view
def rows(trace: Bytes[{REGION[0]}], comp: Bytes[{REGION[1]}], offs: uint256[{OFFS}], gammas: uint256[330]) -> uint256[{9 * Q}]:
    out: uint256[{9 * Q}] = empty(uint256[{9 * Q}])
    u: uint256[3] = empty(uint256[3])
    for k: uint256 in range({Q}):
'''

def body():
    """Per query: the trace row's sums against the gammas, the composition
    row's chunks, its last column."""
    out, pad = [], "        "
    out += [f"{pad}x{c}: uint256 = 0" for c in range(3)] + [f"{pad}y{c}: uint256 = 0" for c in range(3)]
    out.append(f"{pad}o: uint256 = unsafe_sub(offs[k], offs[{FIRST}])")
    out.append(f"{pad}r: uint256 = unsafe_mul(9, k)")
    out.append(f"{pad}# Bound: {W} products below 2^128 each: sums below 2^134.")
    for q in range(-(-W // 4)):
        out.append(f"{pad}w{q}: uint256 = convert(extract32(trace, unsafe_add(o, {16 + 32 * q})), uint256)")
        for r in range(4):
            i = 4 * q + r
            if i >= W:
                break
            out.append(f"{pad}v{i}: uint256 = (w{q} >> {192 - 64 * r}) & M")
            out.append(f"{pad}assert v{i} < P, \"canonical\"")
            out += [f"{pad}x{c} = unsafe_add(x{c}, unsafe_mul(gammas[{3 * i + c}], v{i}))" for c in range(3)]
            out += [f"{pad}y{c} = unsafe_add(y{c}, unsafe_mul(gammas[{3 * (W + i) + c}], v{i}))" for c in range(3)]
    out.append(f"{pad}o = unsafe_sub(offs[unsafe_add({Q}, k)], offs[{FIRST + 1}])")
    for q in range(7):
        out.append(f"{pad}h{q}: uint256 = convert(extract32(comp, unsafe_add(o, {16 + 32 * q})), uint256)")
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
        out.append(f"{pad}out[unsafe_add(r, {c})] = x{c} % P")
        out.append(f"{pad}out[unsafe_add(r, {3 + c})] = y{c} % P")
        out.append(f"{pad}out[unsafe_add(r, {6 + c})] = c{3 * K + c}")
    return out + ["    return out"]
