# NONOS Operating System (AGPL-3.0-or-later)
"""The radix-8 FRI fold as straight-line Vyper (ref/fri.py's fold_leaf):
f'(x^8) = (1/8) sum_j (beta / x)^j g_j, with g_j = sum_k v_k zeta^(-jk) the
inverse DFT of the leaf's eight values, emitted as a radix-2 network on
base-field locals, one per coordinate, and checked here on random inputs."""

import random
import sys
import os

from vygen import P, ROOT

sys.path.insert(0, os.path.join(ROOT, "ref"))
from field import inv, root_of_unity  # noqa: E402

ZETA_INV = inv(root_of_unity(3))
INV8 = inv(8)


def fft(names, w, tag, bound=None):
    """out[j] = sum_k names[k] w^(jk), radix 2: (lines, outputs). Reduced
    lazily: a sum is a plain add, a difference adds the multiple of p above
    its subtrahend, and only a twiddle's product is reduced; bound[name] is a
    value's bound in multiples of p, inputs below p."""
    bound = {} if bound is None else bound
    n = len(names)
    if n == 1:
        return [], names
    le, e = fft(names[0::2], w * w % P, tag + "e", bound)
    lo, o = fft(names[1::2], w * w % P, tag + "o", bound)
    lines, out = le + lo, [None] * n
    for j in range(n // 2):
        c = pow(w, j, P)
        t, tb = (o[j], bound.get(o[j], 1)) if c == 1 else (f"(unsafe_mul({o[j]}, {c}) % P)", 1)
        a, b = f"{tag}{j}", f"{tag}{j + n // 2}"
        lines.append(f"{a}: uint256 = unsafe_add({e[j]}, {t})")
        lines.append(f"{b}: uint256 = unsafe_sub(unsafe_add({e[j]}, {tb * P}), {t})")
        bound[a] = bound[b] = bound.get(e[j], 1) + tb
        out[j], out[j + n // 2] = a, b
    return lines, out


def fold(v, pad):
    """Statements folding the 24 locals v (eight values, three coordinates
    each) with r = (r0, r1, r2) into (f0, f1, f2), declared before. The
    inverse DFT's outputs stay below 8p and the Horner's running value below
    9p, so each product in its inline multiplication is below 2^134."""
    lines, g, bound = [], [], {}
    for c in range(3):
        ls, out = fft([v[3 * k + c] for k in range(8)], ZETA_INV, f"q{c}_", bound)
        lines += ls
        g.append(out)
    assert max(bound.values()) * P < 1 << 67
    # Horner in r from g_7, then times 1/8.
    lines += [f"f{c} = {g[c][7]}" for c in range(3)]
    for j in reversed(range(7)):
        lines += [f"h{j}_0: uint256 = unsafe_add(unsafe_mul(f0, r0), unsafe_mul(2, unsafe_add(unsafe_mul(f1, r2), unsafe_mul(f2, r1)))) % P",
                  f"h{j}_1: uint256 = unsafe_add(unsafe_add(unsafe_mul(f0, r1), unsafe_mul(f1, r0)), unsafe_mul(2, unsafe_mul(f2, r2))) % P",
                  f"h{j}_2: uint256 = unsafe_add(unsafe_add(unsafe_mul(f0, r2), unsafe_mul(f1, r1)), unsafe_mul(f2, r0)) % P"]
        lines += [f"f{c} = unsafe_add(h{j}_{c}, {g[c][j]})" for c in range(3)]
    lines += [f"f{c} = unsafe_mul(f{c}, {INV8}) % P" for c in range(3)]
    return [pad + ln for ln in lines]


def check():
    """The network's outputs are the inverse DFT, on random inputs."""
    names = [f"x{k}" for k in range(8)]
    lines, out = fft(names, ZETA_INV, "q_")
    env = {n: random.randrange(P) for n in names}
    for ln in lines:
        dst, expr = ln.split(": uint256 = ")
        expr = expr.replace("unsafe_add", "_add").replace("unsafe_sub", "_sub").replace("unsafe_mul", "_mul")
        env[dst] = eval(expr, {"P": P, "_add": lambda a, b: a + b, "_sub": lambda a, b: a - b,
                               "_mul": lambda a, b: a * b}, env)
    for j in range(8):
        want = sum(env[f"x{k}"] * pow(ZETA_INV, j * k, P) for k in range(8)) % P
        assert env[out[j]] % P == want, f"output {j}"
