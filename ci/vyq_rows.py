# NONOS Operating System (AGPL-3.0-or-later)
"""The body of t1_rows.vy: per query, the sums of the trace row against the gammas at z
and at gz, the composition chunks' against theirs, and its last column."""

from vyq import FIRST, GAMMAS, K, OFFS, PAIRS, Q, REGION, W

# Where the gammas at gz start: after delta when the set pairs them.
GZ = W + K + 1 if PAIRS else 0

ROWS_HEAD = f'''

@external
@view
def rows(trace: Bytes[{REGION[0]}], comp: Bytes[{REGION[1]}], offs: uint256[{OFFS}], gammas: uint256[{3 * GAMMAS}]) -> uint256[{9 * Q}]:
    out: uint256[{9 * Q}] = empty(uint256[{9 * Q}])
    for k: uint256 in range({Q}):
'''

def body():
    """Per query: the trace row's sums against the gammas, the composition
    row's chunks, its last column."""
    out, pad = [], "        "
    out += [f"{pad}{a}{c}: uint256 = 0" for a in "xy" for c in range(3)]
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
            if GZ:
                out += [f"{pad}y{c} = unsafe_add(y{c}, unsafe_mul(gammas[{3 * (GZ + i) + c}], v{i}))" for c in range(3)]
    if not GZ:
        # The sum of the row serves both points (docs/01, section 1.4): y is x before the chunks.
        out += [f"{pad}y{c} = x{c}" for c in range(3)]
    out.append(f"{pad}o = unsafe_sub(offs[unsafe_add({Q}, k)], offs[{FIRST + 1}])")
    for q in range(7):
        out.append(f"{pad}h{q}: uint256 = convert(extract32(comp, unsafe_add(o, {16 + 32 * q})), uint256)")
        for r in range(4):
            i = 4 * q + r
            if i >= 3 * K + 3:
                break
            out.append(f"{pad}c{i}: uint256 = (h{q} >> {192 - 64 * r}) & M")
            out.append(f"{pad}assert c{i} < P, \"canonical\"")
    # Each chunk's product with its gamma, inline and unreduced: a
    # coordinate below 2^131, and x below 2^136 with all of them.
    for j in range(K):
        g0, g1, g2 = (f"gammas[{3 * (W + j) + c}]" for c in range(3))
        h0, h1, h2 = (f"c{3 * j + c}" for c in range(3))
        out += [f"{pad}x0 = unsafe_add(x0, unsafe_add(unsafe_mul({g0}, {h0}), "
                f"unsafe_mul(2, unsafe_add(unsafe_mul({g1}, {h2}), unsafe_mul({g2}, {h1})))))",
                f"{pad}x1 = unsafe_add(x1, unsafe_add(unsafe_add(unsafe_mul({g0}, {h1}), unsafe_mul({g1}, {h0})), "
                f"unsafe_mul(2, unsafe_mul({g2}, {h2}))))",
                f"{pad}x2 = unsafe_add(x2, unsafe_add(unsafe_add(unsafe_mul({g0}, {h2}), unsafe_mul({g1}, {h1})), "
                f"unsafe_mul({g2}, {h0})))"]
    for c in range(3):
        out.append(f"{pad}out[unsafe_add(r, {c})] = x{c} % P")
        out.append(f"{pad}out[unsafe_add(r, {3 + c})] = y{c} % P")
        out.append(f"{pad}out[unsafe_add(r, {6 + c})] = c{3 * K + c}")
    return out + ["    return out"]
