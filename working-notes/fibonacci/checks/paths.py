"""Exact checks of path reductions. Python 3.9+, standard library."""
from collections import Counter
from functools import cache
from math import gcd, isqrt, prod
from random import Random

if not __debug__:
    raise RuntimeError("Enable assertions")
counts, rng = Counter(), Random(179)


@cache
def ded(a,m):
    """12 m s(a,m) by Dedekind reciprocity."""
    if m == 1:
        return 0
    t,r = divmod(1+a*a+m*m-3*a*m-m*ded(m%a,a),a)
    assert not r
    return t


@cache
def levels(m):
    k,p,phi,primes,terms = m,2,m,[],[(m,1)]
    while k > 1:
        if k%p == 0:
            primes.append(p)
            phi = phi//p*(p-1)
            terms += [(v//p,-s) for v,s in terms]
            while k%p == 0:
                k //= p
        p += 1
    return primes,phi,terms


def R(m,a,C):
    """The signed eta multiplier for a/C at level m."""
    _,phi,terms = levels(m)
    t = phi*ded(a%C,C)
    for v,s in terms:
        t -= v*s*ded(a%(C//v),C//v)
    assert t%C == 0
    return t//C


@cache
def J(m,t):
    return ded(t,m)-ded(t*pow(2,-1,m)%m,m)


@cache
def T(m,c,d):
    """12 times T_m(c,d)-T_m(c,2d), by divisor expansion."""
    assert gcd(m,c,d) == 1
    t = 0
    for v,s in levels(m)[2]:
        a,b = gcd(v,c),gcd(v,d)
        w = v//(a*b)
        t += a*b*s*J(w,c//a*pow(d//b,-1,w)%w)
    return t


def bit(m,c,d):
    t = T(m,c%m,d%m)
    assert t%8 == 0
    return t//8%2


def H(m,c,d):
    return bit(m,c,d)^bit(m//3,c,d)


def saw(m,x):
    return 2*(x%m)-m if x%m else 0


def D(m,c,d):
    """4m times the D difference by direct unit summation."""
    return sum(saw(m,c*x)*(saw(m,d*x)-saw(m,2*d*x))
               for x in range(m) if gcd(m,x) == 1)


def local(m):
    primes,phi,_ = levels(m)
    base = m//prod(p for p in primes if p != 3)
    assert len(primes) >= 2 and m%3 == 0
    for c in range(m):
        s = m//gcd(c,m)
        # 6 m² times the sum of Bernoulli polynomials over units
        residues = [(c*x)%m for x in range(m) if gcd(x,m)==1]
        actual = sum(6*y*(y-m)+m*m for y in residues)
        rad = prod(p for p in primes if s%p == 0)
        mu = (-1)**sum(s%p == 0 for p in primes)
        assert actual == phi*mu*rad*(m//s)**2
        assert (actual-phi*m*m)%16 == 0
        counts["Bernoulli terms"] += 1
        for d in (1,rng.randrange(m)):
            if gcd(c,d,m) != 1:
                continue
            correction = 0
            if len(primes) == 2:
                p = primes[-1]
                correction = ((p%4 == 3 and c*d%base != 0) ^
                              (p%8 in (3,5) and c*d%p != 0))
            raw = D(m,c,d)
            assert raw%8 == 0
            assert bit(m,c,d) == (raw//8%2)^correction
            assert bit(m,d,c) == bit(m,2*c,d)
            assert bit(m,c,d)^bit(m,d,c)^bit(m,c-d,c)^bit(m,c-d,d) == 0
            counts["direct D, correction and four terms"] += 1


def path(a,c):
    """Ordinary continued-fraction convergents with alternating determinants."""
    u,v = (0,1),(1,0)
    result = [v]
    while c:
        k = a//c
        a,c = c,a%c
        u,v = v,(u[0]+k*v[0],u[1]+k*v[1])
        result.append(v)
    return result


def oriented(q,u,v):
    (a,c),(b,d) = u,v
    det = a*d-b*c
    assert abs(det) == 1
    if det == -1:
        return -oriented(q,v,u)
    j0 = (q*q-1)//24
    if c%q == 0:
        return -j0*(b*a if a%2 else 2*d)
    if d%q == 0:
        return -oriented(q,v,(-a,-c))
    t = a%2*T(q,d%q,c%q)+b%2*T(q,c%q,d%q)
    assert t%12 == 0
    return t//12


def check_prime(q,a,C):
    P = path(a,C)
    total = 0
    for u,v in zip(P,P[1:]):
        x = oriented(q,u,v)
        assert (x+oriented(q,v,u))%4 == 0
        for s in (1,-1):
            w = u[0]+s*v[0],u[1]+s*v[1]
            assert (x-oriented(q,u,w)-oriented(q,w,v))%4 == 0
            counts["signed insertions"] += 1
        total += x
    assert (R(q,a,C)-R(q,a,2*C)-4*total)%16 == 0
    counts["signed prime paths"] += 1


def unit_reduction(m,a,C):
    convergents = path(a,C)
    P = [convergents[0]]
    for (x,c),(y,d) in zip(convergents,convergents[1:]):
        if x%2 and y%2:
            P.append((x+y,c+d))
        P.append((y,d))
    def units(c,d):
        assert c%3 and d%3
        return H(m,c,d)
    direct = reduced = 0
    for (x,c),(y,d) in zip(P,P[1:]):
        direct ^= x%2*H(m,d,c)^y%2*H(m,c,d)
        if c%3 and d%3:
            reduced ^= x%2*units(d,c)^y%2*units(c,d)
    # Telescope jumps through H-values at pairs of 3-units.
    for (x,l),(y,c),(z,r) in zip(P,P[1:],P[2:]):
        if c%3:
            continue
        if (r-l)%c:
            l = -l
        assert (r-l)%c == 0
        assert x%2 == z%2
        for weight,scale in [(x%2,1),(y%2,2)]:
            if not weight:
                continue
            step = scale*c
            count = ((r-l)//c*pow(scale,-1,m))%m
            start = l
            for _ in range(count):
                end = start+step
                reduced ^= units(end,start)^units(start,end)
                start = end
            assert (start-r)%m == 0
            counts["telescoped neighbors"] += 1
    assert direct == reduced
    delta = R(m,a,C)-R(m,a,2*C)-R(m//3,a,C)+R(m//3,a,2*C)
    assert (delta-8*reduced)%16 == 0
    counts["paired paths"] += 1
    counts["nonzero paired path sums"] += reduced


def examples(m,trials):
    for _ in range(trials):
        while True:
            C = 2*m*rng.randrange(1,101)
            a = 1+2*m*rng.randrange(-150,151)
            if gcd(a,C) == 1:
                break
        yield a,C


for q in range(5,251,2):
    if any(q%p == 0 for p in range(2,isqrt(q)+1)):
        continue
    assert any((T(q,3*c%q,1)-T(q,c,1)-2*T(q,1,1))%48 for c in range(1,q))
    for a,C in examples(q,80):
        check_prime(q,a,C)

checked = set()
for b,n in [(2,5),(2,7),(2,11),(2,13),(2,17),(2,19),(2,35),(2,55),
            (2,77),(3,5),(3,7),(3,11),(3,35),(4,5),(4,7),(5,5)]:
    m = 3**b*n
    for v in (m,m//3):
        if v not in checked:
            local(v)
            checked.add(v)
    assert any(H(m,c,1) for c in range(m) if c%3)
    for a,C in examples(m,100):
        unit_reduction(m,a,C)
    counts["paired levels"] += 1

for label,value in counts.items():
    print(label,value)
