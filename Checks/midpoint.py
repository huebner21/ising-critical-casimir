"""Exact finite checks of the folded bridge comparison. Python 3.10+."""
from itertools import product
from fractions import Fraction


def compare(rows, cols, q, maxd):
    """Weights proportional to q^(number of matching bonds), q=exp(2K)."""
    n = rows * cols
    states = range(2 ** n)
    edges = [(i, i+1) for i in range(n) if (i+1) % cols]
    edges += [(i, i+cols) for i in range(n-cols)]
    plane = [q**sum(((x >> i) & 1) == ((x >> j) & 1) for i, j in edges)
             for x in states]
    cross = [[q**(n-(x ^ y).bit_count()) for y in states] for x in states]
    # v[d][x] includes the arriving layer, but omits the starting one.
    v = [[int(x == states[-1]) for x in states]]
    for _ in range(2*(maxd+1)):
        v.append([a * sum(b*c for b, c in zip(row, v[-1]))
                  for a, row in zip(plane, cross)])
    last = Fraction(0)
    for d in range(1, maxd+2):
        prob = Fraction(v[d][-1]*v[d][0], v[2*d][0])
        # Independently sum over all possible middle rows.
        den = sum(Fraction(w*z*plane[0], a)
                  for w, z, a in zip(v[d], reversed(v[d]), plane))
        if den != v[2*d][0] or not (0 < prob <= 1):
            raise ArithmeticError(("bridge normalization", rows, cols, q, d))
        if d > 1 and (prob < last or (prob == last) != (n == 1 or q == 1)):
            raise ArithmeticError(("midpoint comparison", rows, cols, q, d))
        last = prob
    return (maxd if n == 1 or q == 1 else 0, maxd+1)


if __name__ == "__main__":
    shapes = [(1, 1), (1, 2), (1, 3), (2, 2), (2, 3)]
    weights = (1, 2, 3, 7)
    length = 30
    tests = [compare(r, c, q, length) for (r, c), q in product(shapes, weights)]
    equal = sum(t[0] for t in tests)
    count = length * len(tests)
    print("Transverse rectangles", shapes, "exp(2K)", weights)
    print("Checked midpoint normalizations", sum(t[1] for t in tests))
    print("Consecutive comparisons", count, "equal", equal, "strict", count-equal)
    print("These finite checks do not certify the limiting force ratio.")
