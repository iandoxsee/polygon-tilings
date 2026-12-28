"""Exact tests of finite-path.md. Python 3.10+ standard library. Run with assertions."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement
from math import gcd
from random import Random

if not __debug__:
    raise RuntimeError("Python assertions must be enabled")
counts = Counter()


def saw_num(x, n):
    """2n times the sawtooth at x/n."""
    return 2*(x % n) - n if x % n else 0


@cache
def S(a, b, c):
    return F(sum(saw_num(a*j, c)*saw_num(b*j, c) for j in range(c)), 4*c*c)


def s(a, c):
    return S(1, a % c, c)


def D(v, c, d):
    return v*S(c % v, d % v, v)


def check_grid(a, b, c):
    M = a*b*c
    # X,Y,Z at position j are 2M times the midpoint values.
    cxy = cyz = czx = delta = 0
    for j in range(M):
        x = a*(2*(j % (b*c))+1-b*c)
        y = b*(2*(j % (a*c))+1-a*c)
        z = c*(2*(j % (a*b))+1-a*b)
        cxy += x*y
        cyz += y*z
        czx += z*x
        delta += (x+a)*(y+b)*(z+c) - (x-a)*(y-b)*(z-c)
    assert delta == 2*(a*cyz+b*czx+c*cxy)+2*M*a*b*c
    for n, t, u, v in [(cyz,a,b,c), (czx,b,c,a), (cxy,c,a,b)]:
        assert 3*n == M*u*v*((t*gcd(u,v))**2-1)
    jumps = S(b,c,a)+S(c,a,b)+S(a,b,c)+F(gcd(a,b,c),4)
    assert F(delta,8*M**3) == jumps
    assert 12*M*jumps == a*a*gcd(b,c)**2+b*b*gcd(c,a)**2+c*c*gcd(a,b)**2
    counts["grid triples"] += 1
    counts["nonprimitive triples"] += int(gcd(a,b,c)>1)


def potential(v, a, c):
    g = gcd(v,c)
    return 12*v*(s(a*(v//g), c//g) - v*s(a,c))


def error(v, c):
    return gcd(v,c)**2-v*v


def check_edge(v, a, c, b, d):
    assert a*d-b*c == 1
    assert S(d,v,c) == s(a*v,c)
    assert S(c,v,d) == -s(b*v,d)
    lhs = 12*D(v,c,d)
    rhs = potential(v,b,d) - potential(v,a,c) + 3*v*(v-1)
    rhs += F(d*error(v,c), c) + F(c*error(v,d), d)
    assert lhs == rhs, (v,a,c,b,d)
    counts["oriented edges"] += 1


def make_path(a, c, rng):
    path = [(a,c)]
    while c > 1:
        prev = (-pow(a,-1,c)) % c
        a, c = (a*prev+1)//c, prev
        path.append((a,c))
    path.append((1,0))
    path.reverse()
    for _ in range(rng.randrange(9)):
        i = rng.randrange(1,len(path))
        path.insert(i, tuple(x+y for x,y in zip(path[i-1], path[i])))
    assert all(a*d-b*c == 1 for (a,c),(b,d) in zip(path,path[1:]))
    return path


def check_path(v, P):
    a,C = P[-1]
    Y = sum(D(v,x[1],y[1]) for x,y in zip(P,P[1:]))
    rhs = potential(v,a,C)+3*v*(v-1)*(len(P)-2)
    for x,y,z in zip(P,P[1:],P[2:]):
        b, r = divmod(x[1]+z[1],y[1])
        assert r == 0 and x[0]+z[0] == b*y[0]
        rhs += b*error(v,y[1])
    residual = 12*Y-rhs
    assert residual == F(P[-2][1]*error(v,C), C)
    if C % v == 0:
        assert residual == 0
        counts["equation (10)"] += 1
    elif residual:
        counts["nonzero endpoint corrections"] += 1
    else:
        counts["other paths"] += 1


for triple in combinations_with_replacement(range(1,25),3):
    check_grid(*triple)

for c in range(1,33):
    for d in range(1,33):
        if gcd(c,d) != 1:
            continue
        a = pow(d,-1,c)-c
        b = (a*d-1)//c
        for v in range(1,41):
            check_edge(v,a,c,b,d)

rng = Random(667331)
for C in range(1,101):
    for _ in range(9):
        a = rng.randint(-2*C, 2*C)
        while gcd(a,C) != 1:
            a = rng.randint(-2*C, 2*C)
        P = make_path(a,C,rng)
        for v in range(1,41):
            check_path(v,P)

def jordan_difference(k, path):
    # J2 and the sum of 12Y + R in the main paper's notation.
    weights = {k:1}
    rest = k
    for p in range(2,k+1):
        if rest % p == 0:
            weights.update({j//p:-a for j,a in weights.items()})
            while rest % p == 0:
                rest //= p
    J2 = sum(e*v*v for v,e in weights.items())
    a,C = path[-1]
    assert C % k == 0
    total = sum(e*(12*sum(D(v,x[1],y[1]) for x,y in zip(path,path[1:]))
                   - potential(v,a,C)) for v,e in weights.items())
    return J2,total


for k in (15,21,35,45,63,105,135,165,225,315):
    for _ in range(10):
        C = 2*k*rng.randint(1,3)
        a = rng.choice([1+2*k,1-2*k])
        while gcd(a,C) != 1:
            a += 2*k
        P = make_path(a,C,rng)
        for i in range(len(P)-1,0,-1):
            if P[i-1][0] % 2 and P[i][0] % 2:
                P.insert(i,tuple(x+y for x,y in zip(P[i-1],P[i])))
        Q = [(b,2*d) if b%2 else (b//2,d) for b,d in P]
        assert all(b*e-d*c == 1 for (b,c),(d,e) in zip(Q,Q[1:]))
        J,F0 = jordan_difference(k,P)
        J1,F1 = jordan_difference(k,Q)
        assert J1 == J and J%64 == 0 and (F0-F1)%J == 0
        counts["weighted differences divisible by J2"] += 1
    S.cache_clear()

for name, value in counts.items():
    print(name, value)
