# NONOS Operating System (AGPL-3.0-or-later)
"""FRI at radix 8 over F_p^3 (stark8/src/fri). Layer l, on s_l <w_l> of size
N_l, is committed as N_l / 8 leaves; leaf i holds the values at the indices
i + k N_l / 8, the points x zeta^k with x = s_l w_l^i."""

import merkle
from field import P, add3, horner3, inv, mul3, root_of_unity, scale3


def fold_leaf(v, x, beta):
    """f'(x^8) = (1/8) sum_j (beta / x)^j sum_k v_k zeta^(-jk)."""
    zi = inv(root_of_unity(3))
    bx = scale3(beta, inv(x))
    acc, r = (0, 0, 0), (1, 0, 0)
    for j in range(8):
        g = (0, 0, 0)
        for k in range(8):
            g = add3(g, scale3(v[k], pow(zi, j * k, P)))
        acc = add3(acc, mul3(r, g))
        r = mul3(r, bx)
    return scale3(acc, inv(8))


def leaf_row(values):
    return [c for v in values for c in v]


def verify(pr, shift, log_n, folds, queries, commit_grind, query_grind, log_arity, t,
           rec=lambda name, v: None, dig=32):
    """Replay FRI on transcript t. Returns each query's (position, layer-0
    leaf values), or raises ValueError naming the refusal."""
    betas = []
    for root, nonce in zip(pr["fri_roots"], pr["commit_nonces"]):
        t.absorb(root)
        if not t.check_grind(nonce, commit_grind):
            raise ValueError("grind")
        betas.append(t.draw_fp3())
        rec("beta", betas[-1])
    t.absorb_fp3(pr["last"])
    if not t.check_grind(pr["query_nonce"], query_grind):
        raise ValueError("grind")
    positions = [t.draw_index(log_n) for _ in range(queries)]
    for pos in positions:
        rec("position", (pos,))
    out = []
    for pos, q in zip(positions, pr["queries"]):
        idx, s, log, expected = pos, shift, log_n, None
        for l, (salt, values, path) in enumerate(q["fri"]):
            m = 1 << (log - 3)
            i, k = idx % m, idx // m
            h = merkle.leaf(salt, leaf_row(values), dig)
            if not merkle.verify(pr["fri_roots"][l], i, h, path, log - 3, log_arity, dig):
                raise ValueError("fri path")
            if expected is not None and expected != values[k]:
                raise ValueError("fold")
            x = s * pow(root_of_unity(log), i, P) % P
            expected = fold_leaf(values, x, betas[l])
            idx, s, log = i, pow(s, 8, P), log - 3
        y = (s * pow(root_of_unity(log), idx, P) % P, 0, 0)
        if horner3(pr["last"], y) != expected:
            raise ValueError("last")
        out.append((pos, q["fri"][0][1]))
    return out
