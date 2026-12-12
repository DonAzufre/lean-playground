"""Verify the dimension-four third-moment chain by exact integer elimination.

Only the standard library is required. Independently of the Lean witness
format, compute the local trace, check all off-block entries, and check both
matrix signs inside each of the 44 incidence classes.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys

EDGES = tuple(combinations(range(4), 2))
ROWS = tuple(product(range(6), repeat=3))
BASIS = [
    "I", "P021", "P102", "P120+P201", "P210",
    "D00", "D01+D10", "D02+D20", "D11", "D12+D21", "D22", "K",
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def skew(a, i, j):
    return int(EDGES[a] == (i, j)) - int(EDGES[a] == (j, i))


@lru_cache(None)
def pair(a, b):
    return tuple(tuple(sum(skew(a, t, i) * skew(b, t, j) for t in range(4))
                       for j in range(4)) for i in range(4))


@lru_cache(None)
def kernel(x, y):
    a, b, c = (pair(x[j], y[2-j]) for j in range(3))
    return sum(a[i][j] * b[j][k] * c[k][i] for i, j, k in product(range(4), repeat=3))


def hodge(x, i):
    a, b = x[(i+1) % 3], x[(i+2) % 3]
    return int(a+b == 5) * (-1 if a in (1, 4) else 1)


@lru_cache(None)
def basis(x, y):
    perm = [int(tuple(x[i] for i in p) == y) for p in permutations(range(3))]

    def d(i, j):
        return int(x[i] == y[j]) * hodge(x, i) * hodge(y, j)

    return (perm[0], perm[1], perm[2], perm[3] + perm[4], perm[5],
            d(0, 0), d(0, 1) + d(1, 0), d(0, 2) + d(2, 0), d(1, 1),
            d(1, 2) + d(2, 1), d(2, 2), kernel(x, y))


def pt(x, y, mask):
    return (tuple(y[t] if t in mask else x[t] for t in range(3)),
            tuple(x[t] if t in mask else y[t] for t in range(3)))


def key(x, mask):
    return tuple(sum((-1 if t in mask else 1) * int(a in EDGES[x[t]]) for t in range(3))
                 for a in range(4))


def groups(mask):
    out = defaultdict(list)
    for x in ROWS:
        out[key(x, mask)].append(x)
    return list(out.values())


def entry(x, y, mask, weights):
    return sum(a*b for a, b in zip(basis(*pt(x, y, mask)), weights, strict=True))


def check_pd(matrix):
    """Bareiss elimination on the upper triangle with positive pivots."""
    n = len(matrix)
    denominator = 1
    require(all(matrix[i][j] == matrix[j][i] for i in range(n) for j in range(i)),
            "matrix is not symmetric")
    for k in range(n):
        pivot = matrix[k][k]
        require(pivot > 0, f"nonpositive leading minor at {k}")
        for i in range(k+1, n):
            for j in range(i, n):
                numerator = pivot * matrix[i][j] - matrix[k][i] * matrix[k][j]
                matrix[i][j], remainder = divmod(numerator, denominator)
                require(remainder == 0, "inexact Bareiss division")
        denominator = pivot


def verify(data):
    require(data["basis"] == BASIS and tuple(map(tuple, data["edges"])) == EDGES,
            "unexpected basis convention")
    scale, rows, masks = data["scale"], data["weights"], data["masks"]
    require(type(scale) is int and scale > 0, "invalid scale")
    require(len(masks) >= 2 and
            all(all(type(t) is int and 0 <= t < 3 for t in mask) and mask == sorted(set(mask))
                for mask in masks), "invalid partial-transpose masks")
    require(len(rows) == len(masks) + 1 and
            all(len(w) == 12 and all(type(x) is int for x in w) for w in rows),
            "invalid coefficient table")
    require(rows[0] == [0]*11 + [scale] and rows[-1][1:] == [0]*11,
            "unexpected endpoints")
    beta = Fraction(rows[-1][0], scale)
    require(2 <= beta <= Fraction(5039701, 2500000), "endpoint outside the claimed bound")
    for i, mask in enumerate(masks):
        blocks = groups(mask)
        require(Counter(map(len, blocks)) == {15: 6, 6: 8, 3: 24, 1: 6},
                "unexpected incidence decomposition")
        keys = {x: key(x, mask) for x in ROWS}
        require(all(not any(basis(*pt(x, y, mask))) for x in ROWS for y in ROWS
                    if keys[x] != keys[y]), f"off-block entry in step {i}")
        for sign in (-1, 1):
            w = [a + sign*b for a, b in zip(rows[i+1], rows[i], strict=True)]
            for g in blocks:
                check_pd([[entry(x, y, mask, w) for y in g] for x in g])
        print(f"d=4 step {i}, mask={mask}, both signs positive definite in 44 blocks")
    print(f"Verified {2*len(masks)} matrices of size 216 with endpoint {beta} I.")


if __name__ == "__main__":
    default = Path(__file__).with_name("dim4.json")
    for file in sys.argv[1:] or [default]:
        verify(json.loads(Path(file).read_text()))
