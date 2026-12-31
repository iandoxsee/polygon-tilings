"""Finite checks for deep-lucas.md. Standard Python 3.10+.
Ian Doxsee used Astra 6.3 extensively. No asymptotic conclusions from these tests.
"""
from math import gcd, prod, isqrt

def factors(n):
    out = []
    p = 2
    while p*p<=n:
        if n%p==0:
            out.append(p)
        while n%p==0:
            n //= p
        p += 1
    if n>1:
        out.append(n)
    return out

def fold(u,n):
    return min(u%n,-u%n)

def op(n,S):
    terms = [1]
    for p in S:
        step = n//p
        if step%p == 0:
            g = 1+step
        else:
            assert p>2
            a = 2 if p==3 else 4
            g = 1+step*((a-1)*pow(step,-1,p)%p)
            if p>=5:
                root = 1+step*pow(step,-1,p)
                assert (root*root-g)%n==0
        assert gcd(g,n)==1 and (g-1)%step==0 and g%n!=1
        terms += [x*g%n for x in terms]
    assert len(set(fold(x,n) for x in terms))==2**len(S)
    # At each smaller level the terms must cancel in pairs.
    for p in S:
        odd = set()
        for x in terms:
            odd.symmetric_difference_update([fold(x,n//p)])
        assert not odd
    return terms

def check():
    totals = [0,0]
    for n in range(61,10001):
        pp = factors(n)
        use = [p for p in pp if p!=2 or n%4==0]
        for bits in range(1,1<<len(use)):
            S = [p for i,p in enumerate(use) if bits>>i&1]
            terms = op(n,S)
            d = prod(S)
            big = d > isqrt(n)
            m = max(pp) if big else n//d
            assert all(x%m in (1,2,4) for x in terms)
            assert m**(2*len(S))>=n
            totals[int(big)] += 1
    return totals

def phases():
    shared = collisions = count = 0
    for n in range(3,451):
        for m in range(3,n+1):
            if n%m:
                continue
            d = n//m
            shared += gcd(m,d)>1
            lifts = [x for x in range(1,n+1,d) if gcd(x,n)==1]
            assert len(lifts)>=sum(gcd(i,m)==1 for i in range(m))
            slopes = {}
            for u in range(1,n):
                if gcd(n,u)!=1 or 2*(u%m)>=m:
                    continue
                b,a = divmod(u,m)
                prev = slopes.setdefault(a,set())
                assert b%d not in prev
                collisions += bool(prev)
                prev.add(b%d)
                for x in lifts[:4]:
                    assert (u*x-a*x-m*b)%n==0
                    count += 1
    return shared,collisions,count

if __name__=='__main__':
    print("small/large product branch",check())
    print("shared divisors, repeated slopes, phase checks",phases())
    print("7 x 11 x 13 example", op(1001,[7,11,13]))
