"""Reproduce finite checks for period-switch.md and smooth-twist.md (SymPy)."""
from math import gcd
from sympy import primerange, divisors, mobius, factorint
from audit_angle import dimension
from prime_window import data


def check_returns():
    count = 0
    for P in range(1, 9):
        for Q in range(2, 25):
            if gcd(P, Q) > 1 or P*P >= 4*Q:
                continue
            for q in primerange(11, 98):
                if Q*(P*P-4*Q) % q == 0:
                    continue
                x, y = 0, 1
                for H in range(1, q+2):
                    x, y = y, (P*y-Q*x) % q
                    if not x:
                        break
                assert not x
                h = H // (H & -H)
                if h < 5 or (Q % 4 == 2 and H % 4 and all(e == 1 for e in factorint(h).values())):
                    continue
                # Compute the exact homogeneous factor via integer divisibility.
                n = H*q
                weights = {d: int(mobius(n//d)) for d in divisors(n)}
                x, y, num, den = 0, 1, 1, 1
                for i in range(1, n+1):
                    x, y = y, P*y-Q*x
                    if weights.get(i) == 1:
                        num *= x
                    elif weights.get(i) == -1:
                        den *= x
                z, r = divmod(num, den)
                assert not r and z % q == 0 and z % (q*q) and z % (8 if Q % 2 else 4) == 1
                count += 1
    print("Exact homogeneous factors", count)
    assert dimension(41) == 20
    # Check a primitive-root shift polynomial, then independently compute
    # its gcd from floor signs by binary long division.
    from sympy import primitive_root
    q = 46489
    assert data(q)[0] == 1
    g = int(primitive_root(q))
    if g % 2 == 0:
        g += q
    x, j = 1, 0
    for i in range(q//2):
        j |= (((g*x)//q) % 2) << i
        x = g*x % q
    a, b = (1 << (q//2)) | 1, j
    while b:
        if b.bit_length() > a.bit_length():
            a, b = b, a
        a ^= b << (a.bit_length()-b.bit_length())
        if a == 0:
            a, b = b, 0
    assert a == 1
    x, y = 0, 1
    for i in range(1,14):
        x,y = y, 7*y-465*x
        assert (x%q == 0) == (i==13)
    assert x == -5342661326926559
    print("Full signature ranks 20 and 23244")
    assert [1, 7, 49-23, 343-2*7*23, 7**4-3*49*23+23**2] == [1,7,26,21,-451]


def check_windows():
    # Test every possible moving endpoint and all admissible references.
    cases = near = 0
    for q in primerange(11, 202):
        e = 1 if q % 4 == 1 else -1
        for h in divisors((q-e)//4):
            if h < 5 or h % 2 == 0:
                continue
            a = 1
            for p in factorint(h):
                a *= p
            D = h*q
            mask = [0]
            for k in range(1, D//2+1):
                x = min(k%q, -k%q)
                mask.append(mask[-1] ^ (1 << x if x and gcd(k,a) == 1 else 0))
            full = (2 << (q//2))-2
            for l in ([0,D//3,D//6] if (q-e)%8 == 0 else [0]):
                assert all(v ^ mask[l] != full for v in mask)
                cases += len(mask)
            if (q,h)==(41,5):
                assert [((mask[49]^mask[34]) >> i)&1 for i in range(1,21)] == [1,0,0,1,0,1,1,1]+[0]*12
    for a,q in [(5,11),(7,13),(11,23)]:
        k = (q+1)//2 if q==2*a+1 else q//2
        assert all(sum(gcd(i,a)==1 for i in range(-k,k+1) if i%q == y)%2
                   for y in range(1,q//2+1))
        near += 1
    print("Cutoff pairs", cases, "near misses without arithmetic", near)


def check_twists():
    pairs = 0
    for h in range(5, 40, 2):
        W = 2*h
        for target in (h+1,h+2):
            for m in range(1, W+1):
                if gcd(m,W) > 1:
                    continue
                d = W + (target*pow(m,-1,W))%W
                assert W < d <= 2*W
                for q in (157, 241, 503):
                    for n in range(m+W, W*W+1, W):
                        if n >= q:
                            break
                        assert d*n%W == d*m%W == target
                        leg = lambda s: pow(s,(q-1)//2,q)
                        assert (leg(d*n) == leg(d*m)) == (leg(n) == leg(m))
                        pairs += 1
    print("Progression transfers", pairs)


def short_certificates():
    from prime_window import mod
    for q,h,I,delta in [(113,7,(1,3,4),3), (2689,21,(1,3,5),2),
                        (7681,15,(1,3,6),4), (9601,75,(1,2,3),2),
                        (14281,357,(1,2,6),3)]:
        g,log = data(q)
        a = 1
        for p in factorint(h):
            a *= p
        assert (q-1)%h == 0 and g.bit_length()-1 == delta
        r = [mod(1<<log[i],g) for i in I]
        assert r[0]^r[1]^r[2] == 0 and all(i%a for i in I)
        assert q//2 > (a-1)*(1+(1 if q==113 else 2)*sum(I))
        print("Short certificate",q,h,I,r)
    from itertools import groupby
    checked = 0
    for q in primerange(11,80):
        for i in range(1,q//2+1):
            for k in range(3*q):
                lists = [tuple(v for v in range(-i-4,4) if abs(y*i+v*q)<=k)
                         for y in range(1,q//2+1)]
                assert sum(1 for _ in groupby(lists)) <= i+1
                checked += 1
    print("Half-interval list changes",checked)


if __name__ == "__main__":
    check_returns()
    check_windows()
    check_twists()
    short_certificates()
