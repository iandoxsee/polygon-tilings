"""Cross-check exact recurrence layers, old-prime stripping and twist obstructions."""
from collections import Counter
from math import gcd, isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("Run without -O")


def primes(bound):
    return [p for p in range(2,bound+1) if all(p%q for q in range(2,isqrt(p)+1))]


def candidates(n, ps):
    for p in ps:
        if n%p:
            continue
        h = n
        while h%p == 0:
            h //= p
        if h <= p+1:
            yield p


def square(a):
    return isqrt(a)**2 == a


def strip(a, b):
    """Remove from a all primes contributing to b."""
    while (d:=gcd(a,b)) > 1:
        a //= d
    return a


def cube(a):
    lo, hi = 0, 1
    while hi**3 < a:
        hi *= 2
    while hi-lo>1:
        mid = (hi+lo)//2
        if mid**3 < a:
            lo = mid
        else:
            hi = mid
    return hi**3 == a


def run():
    count = Counter()
    top = 112
    ps = primes(top)
    primes_of = {n:[p for p in ps if n%p==0] for n in range(2,top+1)}
    divs = {n:[d for d in range(1,n) if n%d==0] for n in range(2,top+1)}
    returns = {n:list(candidates(n,ps)) for n in range(13,top+1)}
    for P in range(1,43):
        for Q in range(-66,67):
            if not Q or gcd(P,Q)>1 or P*P in (Q,2*Q,3*Q,4*Q):
                continue
            count["pairs"] += 1
            delta = P*P-4*Q
            u = [0,1]
            layer = [0,1]
            earlier = abs(delta)
            for n in range(2,top+1):
                u.append(P*u[-1]-Q*u[-2])
                a = abs(u[n])
                assert a
                c, rem = divmod(u[n],prod(layer[d] for d in divs[n]))
                assert not rem
                layer.append(c)
                if n>=13:
                    count["checked"] += 1
                    count["negative signed layers"] += c<0
                    # Direct test, independent of the order law and candidate rule.
                    actual = strip(a,earlier)
                    # LCM over prime-index cuts, computed without using earlier.
                    last, rem = divmod(a,lcm(*(u[n//p] for p in primes_of[n])))
                    assert not rem and last == abs(c)
                    assert strip(last,n) == actual
                    old = last//actual
                    assert len(returns[n]) <= 1
                    assert old == 1 or old in returns[n]
                    assert gcd(actual,old) == 1
                    assert actual % n in (1,n-1)
                    assert square(actual) == (square(last) or any(square(last*p) for p in returns[n]))
                    if old>1:
                        count["returns"] += 1
                        count["return below largest prime"] += old<max(primes_of[n])
                    if n>30:
                        count["above 30 witnessed"] += 1
                        assert not square(actual), (P,Q,n)
                        lower = (2 if n%2 else 1)*n-1
                        if actual < lower**5:
                            assert not cube(actual), (P,Q,n)
                            count["simple below fifth power"] += 1
                            if actual < lower**3:
                                count["simple below third power"] += 1
                    elif square(actual):
                        count["failures from 13 to 30"] += 1
                earlier *= a
    print("Recurrence scan with 1 <= P <= 42 and 1 <= |Q| <= 66")
    print("Admissible pairs only, indices 13 through 112")
    for key, val in sorted(count.items()):
        print(f"{key:36s} {val:>9,}")
    for P,Q,n in ((29,221,18),(1,-1,48),(1,2,30)):
        u=[0,1]
        for i in range(2,n+1):
            u.append(P*u[-1]-Q*u[-2])
        last = abs(u[n])//lcm(*(u[n//p] for p in primes_of[n]))
        a = strip(abs(u[n]),(P*P-4*Q)*prod(u[1:n]))
        print(f"({P},{Q},{n})  last={last}  primitive={a}  old={last//a}")
        if n==18:
            assert 179 in primes(179) and last==a==179**3


if __name__=="__main__":
    run()
