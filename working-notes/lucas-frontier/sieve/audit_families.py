"""Exact, independent finite check of the four real Lucas families (Python 3).
Ian Doxsee used Astra 6.3 extensively.
No primality oracle, factorization, project code or floating point arithmetic.
"""
from math import gcd, isqrt, prod
from collections import Counter

CUT = {4:13, 8:25, 12:13, 24:25}
LAST = 80
DIVISORS = {n: [d for d in range(2,n) if n%d == 0] for n in range(2,LAST+1)}
HARD = (81,125,128,210,243,256,385,512,625,720,900,1024,1155,2187,2310)


def square(x):
    return isqrt(x)**2 == x


def strip(x, blocked):
    # Remove ALL powers supported on blocked primes, without factoring.
    while (g := gcd(x, blocked)) > 1:
        x //= g
        blocked = g
    return x


def test(p,q,last):
    """Use every earlier term to test first occurrence, even for composite n."""
    delta = p*p-4*q
    assert delta > 0 and gcd(p,q)==1
    blocked = delta
    a,b = 0,1
    cyclo = [1]*(last+1)
    for n in range(1,last+1):
        term = abs(b)
        assert term and term%2
        if n>1:
            cyclo[n],rem = divmod(term,prod(cyclo[d] for d in DIVISORS[n]))
            assert rem == 0
            fresh = strip(term,blocked)
            # Fresh is a nonsquare iff some first divisor outside Delta
            # occurs to odd valuation. This test does not use C_n.
            failure = square(fresh)
            assert square(cyclo[n]) == failure,(p,q,n,cyclo[n],fresh)
            if failure:
                yield n,cyclo[n],fresh
        blocked *= term
        a,b = b,p*b-q*a


def fast(p,q,n):
    # Doubling on (U_m,U_{m+1}), independent of sequential evaluation.
    a,b = 0,1
    for digit in bin(n)[2:]:
        a,b = a*(2*b-p*a), b*b-q*a*a
        if digit=="1":
            a,b = b,p*b-q*a
    return abs(a)


def hard(p,q,n):
    # By the strong divisibility property only proper divisors are
    # needed here. This path is secondary to the literal scan above.
    c = {}
    for i in range(2,n+1):
        if n%i:
            continue
        x = fast(p,q,i)
        lower = prod(v for j,v in c.items() if i%j==0)
        c[i],r = divmod(x,lower)
        assert r==0
    assert not square(c[n]) and not square(strip(x,(p*p-4*q)*lower)), (p,q,n)


def main():
    for d,cut in CUT.items():
        fails = Counter()
        examples = {}
        seq = above = extra = 0
        # Sweep both signs of P and odd u, including minimal discriminants.
        for u in range(-15,16,2):
            q = d*u*u
            for p in range(-159,160,2):
                if p*p<=4*q or gcd(p,q)!=1:
                    continue
                seq += 1
                above += LAST-cut+1
                for n,c,f in test(p,q,LAST):
                    assert n < cut,(d,p,u,q,n,c,f)
                    fails[n] += 1
                    ex = (abs(u),abs(p),q,c,f)
                    examples[n] = min(examples.get(n,ex),ex)
        # Large prime powers, many distinct factors, mixed and repeated factors.
        for u in (-15,-3,1,7):
            q = d*u*u
            p = isqrt(4*q)+1
            while gcd(p,q)!=1:
                p+=1
            if u<0:
                p=-p
            for n in HARD:
                hard(p,q,n)
                extra += 1
        print('d',d,'cutoff',cut,'signed parameter pairs',seq,
              'literal tests from cutoff',above,'extra divisor tests',extra)
        print('  failures for 2..80', sorted(fails.items()))
        print('  last failure n, (|u|,|P|,Q,C_n,fresh)',max(fails),examples[max(fails)])
    # Discriminant primes are removed with their *full* valuations.
    # P=7, Q=4 gives Delta=33, U_3=45, and only 5 is fresh.
    assert strip(45,33*7)==5
    assert strip(21,9*5)==7
    # Independent small-index check for arbitrary real-root 4|Q.
    count=0
    for p in range(-159,160,2):
        for q in range(-256,257,4):
            if q and p*p>4*q and gcd(p,q)==1:
                list(test(p,q,3))
                count+=1
    print('  index 2 and 3 tests over both signs of Q',count,'pairs')
    # Explicit small failures, each showing a lower bound on a uniform cutoff.
    for d,p,u,n,r in [(4,19,3,4,17),(12,7,1,4,5),(8,7,1,8,31),(24,71,7,8,2113)]:
        matches = [(c,f) for i,c,f in test(p,d*u*u,n) if i==n]
        assert matches and matches[0][0]==r*r, (d,matches)
    print('All exact checks passed.')


if __name__=="__main__":
    main()
