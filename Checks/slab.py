"""Small exact controls for the four-patch proof. No asymptotic inference."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def free_box(t):
    # Five layers j=-2,...,2, each a free two-site section. No doubled bonds.
    bonds = [(i, i + 1) for i in range(0, 10, 2)] + [(i, i + 2) for i in range(8)]
    rows = []
    for s in product((-1, 1), repeat=10):
        w = t ** sum(s[i] == s[j] for i, j in bonds)
        a = s[2] + s[4] + s[6]
        b = s[3] + s[5] + s[7]
        y, z, yr, zr = s[8], s[9], s[0], s[1]
        rows.append((w, a, b, y, z, yr, zr))
    norm = sum(x[0] for x in rows)
    w, a, b, y, z, yr, zr = zip(*rows)

    def e(*tests):
        return Q(sum(wi * prod(vals) for wi, *vals in zip(w, *tests)), norm)

    def j(c):
        return (e(a, b)*e(y, c) + e(a, y)*e(b, c)
                + e(a, c)*e(b, y) - e(a, b, y, c))/2

    u = [x + v for x, v in zip(a, b)]
    d1 = [x - v for x, v in zip(y, yr)]
    d2 = [x - v for x, v in zip(z, zr)]
    d = [x + v for x, v in zip(d1, d2)]
    jump = j(z) - j(zr)
    assert e(a, b, d1, d2) - e(a, b)*e(d1, d2) == -4*jump
    assert e(u, u, d, d) - e(u, u)*e(d, d) <= -16*jump < 0
    for i, k in product(range(7), repeat=2):
        assert e(*([u]*i + [d]*k)) <= e(*([u]*i))*e(*([d]*k))
    # exp(field)=2. Multiplying each weight by a constant is harmless.
    soft_u, soft_d = [2**(x+6) for x in u], [2**(x+4) for x in d]
    slab = [int(x == 6) for x in u]
    ends = [int(x == 4) for x in d]
    ratio = e(slab, ends)/(e(slab)*e(ends))
    assert ratio <= e(soft_u, soft_d)/(e(soft_u)*e(soft_d)) < 1
    # r(++,1) r(+-,1) / r(+-,4) in this finite free box.
    # Marginals depend on position. Use the actual positions of the faces.
    left_plus = [int(x == v == 1) for x, v in zip(yr,zr)]
    right_plus = [int(x == v == 1) for x, v in zip(y,z)]
    left_minus = [int(x == v == -1) for x, v in zip(yr,zr)]
    # Obtain the adjacent-layer marginal by direct summation on the free chain.
    joint = [0, 0, 0]
    for s in product((-1, 1), repeat=10):
        if s[2:4] == (1, 1):
            ww = t ** sum(s[i] == s[j] for i, j in bonds)
            joint[0] += ww
            joint[1] += ww * (s[:2] == (1, 1))
            joint[2] += ww * (s[:2] == (-1, -1))
    mean = e(left_plus)
    assert mean == e(left_minus) == e(right_plus)
    pp = Q(joint[1], joint[0])/mean
    pm = Q(joint[2], joint[0])/mean
    across = e(left_minus, right_plus)/mean**2
    assert ratio == pp*pm/across
    return jump, ratio


if __name__ == "__main__":
    for t in (2, 3, 5, 7):
        jump, ratio = free_box(t)
        print(f"exp(2K)={t}   J difference={jump}   pinned slab ratio={ratio}")
    print("All four-patch, field and slab identities passed in four free boxes.")
    print("Checks include 196 mixed-power signs up to degree six on either side.")

