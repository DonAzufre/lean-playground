"""Check a rational qutrit fourth-moment certificate using integer arithmetic.

Input entries are 0-based.  On the four-letter words x over {0,1,2}, put
  P_p[x,y] = 1 iff y = (x[p[0]], x[p[1]], x[p[2]], x[p[3]]).
For i=1,...,m define
  G_i = sum_p weights[i-1][p] (P_p + P_p^T) / scale.
G_0 is the local replica kernel K and G_{m+1} = 2 I.
For each i=0,...,m the verifier checks PSD of both
  (G_{i+1} + G_i)^{Gamma_{masks[i]}} and (G_{i+1} - G_i)^{Gamma_{masks[i]}}.
All matrices are multiplied by scale before testing.
"""
from itertools import product
import json
import sys


WORDS = tuple(product(range(3), repeat=4))
SIZE = len(WORDS)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def local(x, y):
    """tr(E_x0^T E_y0 E_x1^T E_y3 E_x2^T E_y2 E_x3^T E_y1).

    The antisymmetric generators satisfy E_a^T E_b = delta_ab I - |b><a|.
    Right multiplication by this matrix uses one column of each row.
    """
    m = [[int(i == j) for j in range(3)] for i in range(3)]
    for a, b in zip(x, (y[0], y[3], y[2], y[1])):
        m = [[(a == b)*row[j] - (j == a)*row[b] for j in range(3)] for row in m]
    return sum(m[i][i] for i in range(3))


def combine(a, b, sign, mask):
    def idx(x, y):
        z = 0
        for j in range(4):
            z = 3*z + (y[j] if j in mask else x[j])
        return z

    def entry(x, y):
        i, j = idx(x, y), idx(y, x)
        return a[i][j] + sign*b[i][j]

    return [[entry(x, y) for y in WORDS] for x in WORDS]


def check_psd(m):
    """Fraction-free symmetric elimination on the upper triangle.

    A positive pivot reduces PSD to PSD of a positive multiple of its
    Schur complement. A zero pivot is allowed only with zero remaining row.
    """
    require(all(m[i][j] == m[j][i] for i in range(SIZE) for j in range(i)),
            "not symmetric")
    d = 1
    rank = 0
    for k in range(SIZE):
        p = m[k][k]
        require(p >= 0, f"negative pivot at {k}")
        if p == 0:
            require(all(v == 0 for v in m[k][k:]), f"zero pivot with nonzero row at {k}")
            continue
        for i in range(k+1, SIZE):
            for j in range(i, SIZE):
                value, rem = divmod(p*m[i][j] - m[k][i]*m[k][j], d)
                require(rem == 0, "inexact Bareiss division")
                m[i][j] = value
        d = p
        rank += 1
    return rank


def main(filename):
    with open(filename, encoding="utf-8") as source:
        cert = json.load(source)
    scale, masks = cert["scale"], cert["masks"]
    weights, perms = cert["weights"], cert["perms"]
    require(type(scale) is int and scale > 0, "invalid scale")
    require(cert["end"] == 2*scale, "expected endpoint 2 I")
    require(len(masks) == len(weights)+1, "wrong number of masks")
    for perm in perms:
        require(all(type(j) is int for j in perm) and sorted(perm) == list(range(4)),
                "invalid permutation")
    for mask in masks:
        require(all(type(j) is int and 0 <= j < 4 for j in mask), "invalid mask")
    for row in weights:
        require(len(row) == len(perms) and all(type(t) is int for t in row), "invalid row")
    g = [[scale*local(x, y) for y in WORDS] for x in WORDS]
    for i, mask in enumerate(masks):
        if i < len(weights):
            def entry(x, y):
                return sum(t for t, perm in zip(weights[i], perms)
                           if all(x[perm[j]] == y[j] for j in range(4)))
            h = [[entry(x, y) + entry(y, x) for y in WORDS] for x in WORDS]
        else:
            h = [[2*scale*int(x == y) for y in WORDS] for x in WORDS]
        ranks = [check_psd(combine(h, g, sign, mask)) for sign in (-1, 1)]
        print(f"i={i}  mask={mask}  ranks(-,+)={ranks}")
        g = h
    print(f"Verified {2*len(masks)} PSD matrices of size {SIZE} with endpoint 2 I.")


if __name__ == "__main__":
    main(sys.argv[1])
