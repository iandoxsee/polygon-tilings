"""Exact checks accompanying large-divisor-supply.md. Python 3.10+, stdlib only."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("Assertions required")


def log_bounds(n):
    """Rational enclosure for log of a positive integer, via 2 atanh."""
    assert n > 0

    def part(a, b):
        z = F(a-b, a+b)
        assert 0 <= z <= F(1,3)
        v = 2*sum(z**j / j for j in range(1,31,2))
        return v, v+2*z**31/(31*(1-z*z))

    j = n.bit_length()-1
    c, d = part(2, 1)
    a, b = part(n, 1 << j)
    return a+j*c, b+j*d


def margins():
    lo = lambda n: log_bounds(n)[0]
    hi = lambda n: log_bounds(n)[1]
    L = 10**8
    delta = F(1,10**5)
    assert all(t-t//2-t//3-t//5+t//30 in (0,1) for t in range(30))
    assert lo(2)/2+lo(3)/3+lo(5)/5-hi(30)/30 > F(921,1000)
    assert 4*hi(2) < 3 and lo(2) > F(2,3)
    # L^6*x^(-.0025) is <10^(-12). All larger exponential savings suffice too.
    assert 6*hi(L)+12*hi(10) < F(25,10000)*L
    assert (5*L**2+12000*L**6)*F(1,10**12*L**6) < F(1,10**6)
    assert 12*26 < 360 and 4*360*8 < 12000
    mid = F(485,1000)
    loss = (3*(12+mid*3*hi(L))+F(1,10**6))/(L-3*hi(L)) + F(1,L**2)
    assert loss < F(1,1000)
    assert F(40,L) + F(6,10**12) < F(1,10000)
    assert F(2,1)*(F(5,1000)+F(10,L))/F(995,1000) < F(11,1000)
    high = 2*(F(45,1000)+F(12,L))*(F(1000,465)+F(1000,420))
    assert high < F(409,1000)
    assert 20 < F(5,1000)*(1-delta)*L
    assert 800/(1-delta)**2 + 1 < 810
    assert 810*F(272,100)*(delta+F(1,L)) < F(23,1000)
    assert (1-mid)*F(92,100)-F(2+10+230+110+4090,10000) > F(2,100)
    kappa = F(999999,1000000)
    u = (1+delta/2)*1000/kappa
    assert hi(10**4*(1+1001*L)) < F(5,1000)*L
    assert 1000 < u < 1001
    assert (1-delta)*u+hi(2)/L < F(999997,1000)
    print("Checked floor weights, logarithmic margins, overlap exponents")


def prime(n):
    return n >= 2 and all(n % d for d in range(2,isqrt(n)+1))


def factors(n):
    return [p for p in range(2,n+1) if prime(p) and not n%p]


def von_mangoldt(n):
    fac = factors(n)
    return fac[0] if len(fac) == 1 else 1  # exponential of Lambda


def mu(n):
    fac = factors(n)
    return (-1)**len(fac) if prod(fac) == n else 0


def vaughan():
    # Multiply rationals to encode addition of logarithms without rounding.
    end = 240
    for U in [2,3,7,11,16]:
        identity = [F(1) for _ in range(end+1)]
        for a in range(1,end+1):
            if a <= U:
                identity[a] *= von_mangoldt(a)
            for b in range(1,end//a+1):
                if a <= U:
                    identity[a*b] *= F(b)**mu(a)
                if (a <= U) != (b <= U):
                    continue
                weight = -mu(a) if a <= U else mu(a)
                term = F(von_mangoldt(b))**weight
                for t in range(a*b,end+1,a*b):
                    identity[t] *= term
        assert all(identity[n] == von_mangoldt(n) for n in range(1,end+1))
    print("Checked the truncated Vaughan identity at 1200 inputs")


def sieve(m,z,Y):
    squarefree = [d for d in range(1,z+1) if mu(d)]

    def w(d):
        return F(prod(1 if m%p == 0 else 2 for p in factors(d)),d)

    def h(d):
        return prod(w(p)/(1-w(p)) for p in factors(d))

    G = sum(h(d) for d in squarefree)
    wt = {d: mu(d)*h(d)/(G*w(d))*sum(h(j) for j in squarefree if
          j*d <= z and gcd(d,j) == 1) for d in squarefree}
    assert wt[1] == 1 and all(abs(c) <= 1 for c in wt.values())
    for k in squarefree:
        assert sum(w(d)*wt[d] for d in squarefree if d%k==0) == mu(k)*h(k)/G
    density = sum(wt[d]*wt[e]*w(lcm(d,e)) for d in squarefree for e in squarefree)
    assert density == 1/G
    actual = 0
    weighted = 0
    for a in range(1,Y+1):
        divs = [d for d in squarefree if a*(m*a+1)%d == 0]
        actual += len(divs) == 1
        weighted += sum(wt[d] for d in divs)**2
    assert actual <= weighted and abs(weighted-Y/G) <= z**4


if __name__ == "__main__":
    margins()
    vaughan()
    for m in [2,6,14,30,100]:
        for z in [5,10,21,30]:
            sieve(m,z,2000)
    print("Checked exact sieve weights, main term and remainder at 20 inputs")

