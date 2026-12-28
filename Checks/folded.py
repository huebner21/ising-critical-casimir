"""Small, exact checks of Section 3.2 and Appendix A. Run using Python 3.10+."""
from collections import defaultdict
from fractions import Fraction
from itertools import product


def check(value, context):
    if not value:
        raise ArithmeticError(context)


def chain(q, fields):
    """Endpoint table using q^(# equal edges) and fields in units of K."""
    h, *rest = fields
    t = [[1, 0], [0, q**h]]
    for h in rest:
        t = [[q*a + b, (a + q*b)*q**h] for a, b in t]
    (a, b), (c, e) = t
    d = len(rest)
    z = a+b+c+e
    cov = (a*e-b*c)/z**2
    check(a*e-b*c == (q*q-1)**d*q**sum(fields), (q, fields))
    lower = (q-1/q)**d/(4**(d+1)*q**(d+6*(d+1)))
    check(cov >= lower > 0, (q, fields, cov, lower))


def folded(d, w, q):
    """Free (2d+1)-by-w box, y and z on the positive outside face."""
    bonds = [(i, i+1) for i in range((2*d+1)*w) if (i+1) % w]
    bonds += [(i, i+w) for i in range(2*d*w)]
    totals = defaultdict(int)
    # X=(central left,central right,outer left,outer right,mirrors).
    indices = [d*w, d*w+w-1, 2*d*w, (2*d+1)*w-1, 0, w-1]
    for bits in range(1 << ((2*d+1)*w)):
        key = tuple(1 if (bits>>i) & 1 else -1 for i in indices)
        match = sum(((bits>>i) ^ (bits>>j)) & 1 == 0 for i,j in bonds)
        totals[key] += q**match
    den = sum(totals.values())

    def mean(f):
        return Fraction(sum(f(x)*p for x,p in totals.items()), den)

    def cov(f, g):
        return mean(lambda x:f(x)*g(x)) - mean(f)*mean(g)

    def j(i,k,r,s):
        def g(a,b):
            return mean(lambda x:x[a]*x[b])
        four = mean(lambda x:x[i]*x[k]*x[r]*x[s])
        return (g(i,k)*g(r,s)+g(i,r)*g(k,s)+g(i,s)*g(k,r)-four)/2

    count = 0
    for i,k,r,s in product(range(2),repeat=4):
        lhs = cov(lambda x:x[i]*x[k],lambda x:(x[2+r]-x[4+r])*(x[2+s]-x[4+s]))
        rhs = -4*(j(i,k,2+r,2+s)-j(i,k,2+r,4+s))
        check(lhs == rhs and lhs <= 0, (i,k,r,s,lhs,rhs))
        count += 1
    def u(x):
        return x[0]+x[1]
    def delta(x):
        return x[2]+x[3]-x[4]-x[5]
    for i,k in product(range(1,7),repeat=2):
        test = cov(lambda x:u(x)**i,lambda x:delta(x)**k)
        check((test == 0 if i%2 or k%2 else test <= 0), (i,k,test))
        count += 1
    # Use exp(log(2)*u), exp(log(2)*delta), so the ratio is rational.
    m = lambda x: Fraction(2)**u(x)
    n = lambda x: Fraction(2)**delta(x)
    pinned_m = lambda x: int(u(x)==2)
    pinned_n = lambda x: int(delta(x)==4)
    def ratio(f,g):
        return mean(lambda x:f(x)*g(x))/(mean(f)*mean(g))
    soft = ratio(m,n)
    hard = ratio(pinned_m,pinned_n)
    check(0 < hard <= soft <= 1, (d,w,q,hard,soft))
    check((soft == 1) == (q == 1), (d,w,q))
    return count, hard, soft


if __name__ == '__main__':
    chains = 0
    for q,d in product([Fraction(3,2),Fraction(2),Fraction(7)],range(1,5)):
        for fields in product([-6,-1,0,1,6],repeat=d+1):
            chain(q,fields)
            chains += 1
    print('Exact vertical-chain cases:',chains)
    tests = 0
    for d,w in [(1,2),(1,3),(1,4),(2,2),(2,3)]:
        for q in (1,2,3,7):
            count,hard,soft = folded(d,w,q)
            tests += count
            if (d,w,q)==(1,2,2):
                print('One example (d,width,exp(2K)) = (1,2,2). Pinned ratio',hard,'soft ratio',soft)
    print('Cumulant identities and mixed covariance checks:',tests)
    print('Soft-field to pinning comparisons: 20')
    print('No finite enumeration proves a uniform lower bound or a scaling limit.')
