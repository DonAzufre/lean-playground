"""Exact checks on two proposed Fourier support tests, independent of Lean.

Run with Python 3.9+ in normal mode. The examples are auxiliary integer
vectors, not phase vectors or walks. See docs/MixedCycles.md for the proofs
relating these computations to the proposed tests.
"""

from collections import Counter
from itertools import product
from math import gcd, lcm, prod


def color(profile):
    """Give the origin the unique odd color, then color pairs j and -j."""
    odd, = [i for i, size in enumerate(profile) if size % 2]
    colors = [odd] * sum(profile)
    k = 1
    for i, size in enumerate(profile):
        for _ in range(size // 2):
            colors[k] = colors[-k] = i
            k += 1
    assert tuple(colors.count(i) for i in range(3)) == profile
    return colors


def divmod_monic(a, b):
    """Integer polynomial division, constant coefficients first."""
    assert b[-1] == 1
    r = list(a)
    q = [0] * max(0, len(a) - len(b) + 1)
    for i in reversed(range(len(q))):
        q[i] = r[i + len(b) - 1]
        if q[i]:
            for j, c in enumerate(b):
                r[i + j] -= q[i] * c
    assert not any(r[len(b) - 1:])
    return q, r[:len(b) - 1]


def fourier_support(f):
    """A root of order d annihilates f iff the cyclotomic polynomial divides f."""
    n = len(f)
    phi = {}
    support = set()
    for d in range(1, n + 1):
        if n % d:
            continue
        cyclo = [-1] + [0] * (d - 1) + [1]
        for e, g in phi.items():
            if d % e == 0:
                cyclo, remainder = divmod_monic(cyclo, g)
                assert not any(remainder)
        phi[d] = cyclo
        orbit = {j for j in range(n) if n // gcd(n, j) == d}
        assert len(orbit) == len(cyclo) - 1
        if any(divmod_monic(f, cyclo)[1]):
            support.update(orbit)
    return support


def grid(sizes):
    axes = [color(profile) for profile in sizes]
    n = prod(map(len, axes))
    return [tuple(a[i % len(a)] for a in axes) for i in range(n)]


def check(f, primes, size):
    n = len(f)
    assert n == prod(primes)
    assert all(f[-i] == f[i] for i in range(n))
    support = {i for i, v in enumerate(f) if v}
    for p in primes:
        counts = Counter(i % (n // p) for i in support)
        assert 2 * max(counts.values()) < p
    freq = fourier_support(f)
    assert freq == {i for i in range(n) if gcd(i, n) > 1 and (i or sum(f))}
    assert len(support) == len(freq) == size
    print(f"n={n}, weight={size}, Fourier weight={len(freq)}, DC={sum(f)}")
    return support


def example_1015():
    points = grid(((1, 2, 2), (3, 2, 2), (5, 10, 14)))
    f = [(x == y) + (y == z) + (z == x) - 1 for x, y, z in points]
    assert sum(f) == -10
    check(f, (5, 7, 29), 343)


def example_3913():
    primes = (7, 13, 43)
    sizes = ((3, 2, 2), (6, 6, 1), (18, 7, 18))
    points = grid(sizes)
    f = [int(x == y == z) - int(x == (z + 1) % 3 and y == (z + 2) % 3)
         for x, y, z in points]
    assert sum(f) == 0
    support = check(f, primes, 888)

    # The basis columns sum to zero. Dividing by the color multiplicities
    # gives a tensor whose height sums to zero on every prime-order coset.
    basis = ((1, 0), (0, 1), (-1, -1))
    tensor = (648, -14, -621, -27, -269, -154, 197, 168)
    scale = lcm(*(prod(s) for s in product(*sizes)))

    def height(x, y, z):
        den = sizes[0][x] * sizes[1][y] * sizes[2][z]
        num = sum(c * basis[x][i] * basis[y][j] * basis[z][k]
                  for c, (i, j, k) in zip(tensor, product(range(2), repeat=3)))
        return num * (scale // den)

    h = [height(*point) for point in points]
    n = len(h)
    assert all(h[-i] == h[i] for i in range(n))
    for p in primes:
        step = n // p
        assert all(sum(h[i::step]) == 0 for i in range(step))
    high, low = max(h), min(h)
    assert low > -high
    assert support == {i for i, v in enumerate(h) if v == high}

    # The opposite extreme is trapped in short intervals on the CRT grid.
    bottom = {i for i, v in enumerate(h) if v == low}
    intervals = ((-1, 3), (-3, 7), (13, 18))
    assert all(all((i - a) % p < width for p, (a, width) in zip(primes, intervals))
               for i in bottom)
    lower = prod(p + 1 - width for p, (_, width) in zip(primes, intervals))
    assert len(bottom) == 324 and lower == 910 > len(bottom)
    print(f"Bottom weight={len(bottom)}, lower bound on Fourier weight={lower}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep all checks active.")
    example_1015()
    example_3913()
