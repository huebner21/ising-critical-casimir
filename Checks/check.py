"""Finite-volume diagnostics for Paper/main.tex. Requires only Python >= 3.10."""
from itertools import product
from collections import Counter
from fractions import Fraction

counts = Counter()
sections = [(1, 1), (1, 3), (2, 2), (2, 3)]
couplings = (2, 3, 7)  # q = exp(2K)


def check(test, name):
    if not test:
        raise ArithmeticError((name, rows, cols, q))
    counts[name] += 1


def face(j, a, b=1):
    """Integer terminal weights with exp(2J)=j, exp(2h)=a/b, up to scale."""
    return [j**inplane[u] * a**u.bit_count() * b**(size-u.bit_count()) for u in spins]


def flip_check(j, a, b):
    # The outer half-weight factors cancel or combine in the two ratios.
    flip_vector(face(j, a, b))


def flip_vector(v):
    """Use the exact physical face weights (no square-root gauge)."""
    scaled = [Fraction(x, y) for x, y in zip(v, bulk)]
    tv = propagate(v)
    t2plus = propagate(face(q, q))
    for u in spins:
        for i in range(size):
            w = u | (1 << i)
            if w == u:
                continue
            check(scaled[w]*t2plus[u] >= scaled[u]*t2plus[w], 'relative lower tilt')
            check(tv[w]*scaled[u] <= tv[u]*scaled[w], 'bridge tilt')


def propagate(x):
    return [sum(a*b for a, b in zip(row, x)) for row in cross]


def pattern(offset):
    """Positive inhomogeneous walls. Choose each exp(2h_i) exactly at
    the sufficient threshold, with one final common integer denominator.
    Each edge has exp(2J) in {1,q,2q}, depending on its position."""
    qs = [int((1,q,2*q)[(j+offset)%3]) for j in range(len(bonds))]
    fields = []
    for i in spinsites:
        disc = 1
        strength = 1
        for e,w in zip(bonds,qs):
            if i in e:
                disc *= max(w,q)//min(w,q)
                strength *= w
        z = max(q**5,q*disc*strength)
        fields.append((disc*(q*z+1),q+z))
    res = []
    for u in spins:
        weight = 1
        for (i,j),w in zip(bonds,qs):
            if ((u>>i) & 1) == ((u>>j) & 1):
                weight *= w
        for i,(a,b) in enumerate(fields):
            weight *= a if ((u>>i) & 1) else b
        res.append(weight)
    return res


def curvature(left, right, hard):
    x = left[:]
    plus, minus = [], []
    for _ in range(30):
        y = propagate(x)
        plus.append(sum(a*b for a, b in zip(y, right)))
        minus.append(sum(a*b for a, b in zip(y, reversed(right))))
        x = [a*b for a, b in zip(y, bulk)]
    for i in range(1, len(plus)-1):  # centers d=2,...,29
        label = 'hard' if hard else 'surface'
        check(plus[i]**2 <= plus[i-1]*plus[i+1], label+' ++ convex')
        check(minus[i]**2 >= minus[i-1]*minus[i+1], label+' +- concave')
        if hard:
            check((plus[i]*minus[i])**2 >= plus[i-1]*minus[i-1]*plus[i+1]*minus[i+1],
                  'hard ++/+- product concave')


def trace_check():
    # Nonsymmetric transfer similar up to scale to T. Check period doubling
    # by explicit cycles for n=2 and by matrix powers for n=2,...,8.
    tr = [0]*16
    for u in spins:
        x = [int(u == w) for w in spins]
        for j in range(len(tr)):
            x = [a*b for a, b in zip(bulk, propagate(x))]
            tr[j] += x[u]
    loop = sum(bulk[u]*bulk[v]*bulk[w]*bulk[z]*cross[u][v]*cross[v][w]*cross[w][z]*cross[z][u]
               for u,v,w,z in product(spins, repeat=4))
    check(tr[3] == loop, 'direct four-layer partition')
    for j in range(2, 16):
        check(tr[j-1]**2 <= tr[j-2]*tr[j], 'periodic log convex')
    for n in range(2, 9):
        check(tr[2*n-1] <= tr[n-1]**2, 'periodic pressure doubling')


for (rows, cols), q in product(sections, couplings):
    size = rows*cols
    spins = range(2**size)
    spinsites = range(size)
    bonds = [(i, i+1) for i in range(size) if i % cols != cols-1]
    bonds += [(i, i+cols) for i in range(size-cols)]
    inplane = [sum(((u >> a) & 1) == ((u >> b) & 1) for a,b in bonds) for u in spins]
    cross = [[q**(size-(u ^ v).bit_count()) for v in spins] for u in spins]
    bulk = face(q, 1)
    hard = [int(u == spins[-1]) for u in spins]
    # At J=K use the proposed threshold h=b_K(5K) exactly.
    threshold = (q, q**6+1, q**5+q)
    weak_plane = (1, q**5, 1)
    strong_plane = (2*q, 16*q, 1)
    for args in (threshold, weak_plane, strong_plane):
        flip_check(*args)
    curvature(hard, hard, True)
    curvature(face(*threshold), face(*threshold), False)
    curvature(face(*weak_plane), face(*strong_plane), False)
    curvature(face(*threshold), face(*strong_plane), False)
    left, right = pattern(0), pattern(1)
    flip_vector(left)
    flip_vector(right)
    curvature(left, right, False)
    if size <= 4:
        trace_check()
print('Free transverse edges. Sections', sections, 'q = exp(2K)', couplings)
for name, count in sorted(counts.items()):
    print(f'{name:34s} {count:5d} passed')
print('Total',sum(counts.values()),'finite identities or inequalities.')
print('No infinite-volume or continuum inference is tested.')
