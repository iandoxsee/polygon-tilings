"""Compare every slope and cutoff with the original paired floors.
Uses actual primes, the two uncombined reference sums and the original
coprimality filter. Python 3.10+, standard library.
"""
from math import gcd, isqrt, prod
from itertools import combinations


def prime(n):
    return n > 1 and all(n%i for i in range(2,isqrt(n)+1))


def symbol(n, r):
    ps = [p for p in range(2,n+1) if n%p == 0 and prime(p)]
    return sum(2*pow(r,-1,n//prod(w)) > n//prod(w)
               for j in range(len(ps)+1) for w in combinations(ps,j))%2


def audit(h, e):
    q = next(c*h+e for c in range(4,500,2) if prime(c*h+e))
    n = h*q
    assert q%h == e%h and q>2*h
    reduced = {v for v in range(1,h+1) if h%v==0 and
               all((h//v)%(i*i) for i in range(2,isqrt(h//v)+1))}
    live = {(a,y) for a in range(h//2+1) for y in range(2*h)}
    counts = []
    total = 0
    for u in range(3,2*h,2):
        if gcd(u,h)>1:
            continue
        t = (e*(u-1))%(2*h)
        r = 1+t*q
        goal = symbol(n,r)^symbol(h,r)
        assert goal == sum(2*((e*(pow(u,-1,v)-1))%v)>v for v in reduced)%2
        table = []
        for a in range(h//2+1):
            w = [0]
            for j in range(1,2*h):
                bit = (((u-1)*j+a)//h + u*j//h + j//h)%2
                w.append(w[-1]^(bit if gcd(j,h)==1 else 0))
            table.append([x^w[a] for x in w])
        live = {(a,y) for a,y in live if table[a][y]==goal}
        counts.append((u,len(live)))
        actual = 0
        for k in range(n//2+1):
            if gcd(k,n)==1:
                actual ^= (r*k//n+r*k//h+k//h)%2
            y = (k if e==1 else -k-1)%(2*h)
            assert actual == table[k//q][y]
            total += 1
    print(h,q,e,total,len(live))
    if h==105:
        print('first 12 slopes and counts',counts[:12])
    if h>=11:
        assert not live
    return total


if __name__=='__main__':
    print('h q sign comparisons survivors')
    print('total',sum(audit(h,e) for h in (3,5,7,9,11,15,21,25,27,35,45,49,75,105)
                      for e in (-1,1)))
