"""Exact controls for Section 5.4. Python 3.10 or later, standard library only."""
from fractions import Fraction as Q
from itertools import product


def states(n):
    return tuple(product((0, 1), repeat=n))


def prob(data, pred):
    return Q(sum(w for z, w in data.items() if pred(z)), sum(data.values()))


def given(data, pred):
    return {z: w for z, w in data.items() if pred(z)}


def require(test):
    if not test:
        raise ArithmeticError('Section 5 control failed')


# Four sites on a cubic star. The earlier separator pins X,Y receive
# likelihood ratios 9:1 for plus. Test the central spin against the next
# patch V. In this example a pathwise use of the unpinned range fails.
star = {(x, y, v, i): 3 ** ((x == i)+(y == i)+(v == i)) * 9**(x+y)
        for x, y, v, i in states(4)}


def spread(d):
    def response(v):
        return prob(given(d, lambda z: z[2] == v), lambda z: z[3] == 1)
    return response(1) - response(0)


def fix(i):
    return lambda z: z[:2] == i


before = spread(star)
after = {i: spread(given(star, fix(i))) for i in states(2)}
averaged = sum(prob(star, fix(i))*after[i] for i in states(2))
require(averaged < before < after[0, 1])
print('Earlier-pin example, absolute response for the central plus event')
print('Unpinned range', before)
print('Range after opposite earlier pins', after[0, 1])
print('Average over the actual earlier pins', averaged)

# A 2 by 3 Ising rectangle with free sides and inhomogeneous site fields
# on the first two columns. First column = earlier pins X. Second
# column = new patch U. Third column = tested end I. The reference law
# has no fields. Vary q = exp(2K) and interior likelihoods independently.
# For the rare-label step, earlier and new pins form the separator.
edges = [(0,1),(2,3),(4,5),(0,2),(1,3),(2,4),(3,5)]
labels = states(2)
lo, hi = labels[0], labels[-1]
runs = odds = ranges = increments = 0
for q in (2, 3, 7):
    base = {z: q**sum(z[a]==z[b] for a,b in edges) for z in states(6)}
    prior = {i: prob(base, lambda z: z[4:] == i) for i in labels}
    for ratios in product((Q(1,5), Q(1), Q(5)), repeat=4):
        runs += 1
        law = {z: w*ratios[0]**z[0]*ratios[1]**z[1]*ratios[2]**z[2]*ratios[3]**z[3]
               for z,w in base.items()}

        def prediction(data, i):
            return prob(data, lambda z: z[4:] == i) / prior[i]

        def at_patch(u):
            return given(law, lambda z: z[2:4] == u)

        def at_x(x):
            return given(law, fix(x))

        f = {(x,u,i): prediction(given(at_x(x), lambda z: z[2:4] == u), i)
             for x,u,i in product(labels,repeat=3)}
        B = max(max(s,1/s) for s in f.values())
        e = max(abs(prediction(at_patch(u),i)/prediction(law,i)-1)
                for u,i in product((lo,hi),repeat=2))
        for x in labels:
            for u,v in product(labels,repeat=2):
                for i in labels:
                    if all(a<=b for a,b in zip(u,v)):
                        require(f[x,v,lo]/f[x,u,lo] <= f[x,v,i]/f[x,u,i] <= f[x,v,hi]/f[x,u,hi])
                        odds += 1
                    total = f[x,hi,hi] - f[x,lo,hi] + f[x,lo,lo] - f[x,hi,lo]
                    require(abs(f[x,v,i]-f[x,u,i]) <= B**2 * total)
                    ranges += 1
        for i in labels:
            inc = sum(prob(law, lambda z: z[:4]==x+u)*abs(f[x,u,i]-prediction(at_x(x),i))
                      for x,u in product(labels,repeat=2))
            require(inc <= 4*B**3*e)
            increments += 1
print('Finite posterior laws', runs)
print('Ordered odds bounds', odds)
print('Arbitrary-patch range comparisons', ranges)
print('Averaged rare-label increments', increments)
print('No infinite-volume assertion is tested.')
