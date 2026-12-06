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


def fft(names, w, tag):
    """out[j] = sum_k names[k] w^(jk), radix 2: (lines, outputs)."""
    n = len(names)
    if n == 1:
        return [], names
    le, e = fft(names[0::2], w * w % P, tag + "e")
    lo, o = fft(names[1::2], w * w % P, tag + "o")
    lines, out = le + lo, [None] * n
    for j in range(n // 2):
        c = pow(w, j, P)
        t = o[j] if c == 1 else f"(unsafe_mul({o[j]}, {c}) % P)"
        a, b = f"{tag}{j}", f"{tag}{j + n // 2}"
        lines.append(f"{a}: uint256 = unsafe_add({e[j]}, {t}) % P")
        lines.append(f"{b}: uint256 = unsafe_sub(unsafe_add({e[j]}, P), {t}) % P")
        out[j], out[j + n // 2] = a, b
    return lines, out


def fold(v, pad):
    """Statements folding the 24 locals v (eight values, three coordinates
    each) with r = (r0, r1, r2) into (f0, f1, f2), declared before."""
    lines, g = [], []
    for c in range(3):
        ls, out = fft([v[3 * k + c] for k in range(8)], ZETA_INV, f"q{c}_")
        lines += ls
        g.append(out)
    # Horner in r from g_7, then times 1/8.
    lines += [f"f{c} = {g[c][7]}" for c in range(3)]
    for j in reversed(range(7)):
        lines.append("f0, f1, f2 = f3.mul3(f0, f1, f2, r0, r1, r2)")
        lines += [f"f{c} = unsafe_add(f{c}, {g[c][j]}) % P" for c in range(3)]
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
        assert env[out[j]] == want, f"output {j}"
