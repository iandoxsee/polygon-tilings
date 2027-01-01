"""Independent recursion on prime powers and odd geometric sum for the trace."""
from math import gcd, isqrt, lcm
from pathlib import Path
from functools import cache
from multiprocessing import Pool

if not __debug__:
    raise RuntimeError("enable assertions")

limit = 1211
budget = 8*limit
primes = [n for n in range(3,budget+2,2)
          if all(n%i for i in range(3,isqrt(n)+1,2))]


def conductors(i=0, n=1, cost=1, ds=(1,), scale=1):
    # cost = phi(n)/2^h, scale = n/rad(n)
    if n>1:
        yield cost,n,ds,scale
    for j in range(i,len(primes)):
        p = primes[j]
        t = cost*(p-1)
        if t>budget:
            break
        extended = ds + tuple(d*p for d in ds)
        yield from conductors(j+1,n*p,t,extended,scale)
        t = (t//2)*p
        u = p
        while t<=budget:
            yield from conductors(j+1,n*p*u,t,extended,scale*u)
            u *= p
            t *= p


odd = sorted(conductors())
sf = {n:ds for _,n,ds,s in odd if s==1 and n<=limit}
sf[1] = (1,)


def trace(m,e,frequencies):
    inv = pow(e,-1,m)
    half = (m-1)//2
    # (1+t)^(-1) = t + t^3 + ... + t^(m-2) at nontrivial m-th roots.
    # Count i+2h+1 divisible by each frequency, for 0<=h<half.
    rows = [(k, (k+1)//2, (half+k-1)) for k in frequencies]
    def bit(x):
        i = x*inv % m
        r = 0
        for k,back,stop in rows:
            start = (-(i+1)*back) % k
            r ^= (stop-start)//k
        return r&1
    return bit


def passed(d,n,power,ds):
    e = max(4,power)
    if n==1:
        m = lcm(3,d)
        g = trace(m,e,sf[m] if m in sf else sf[d]+tuple(3*a for a in sf[d]))
    else:
        m = d*n
        g = trace(m,e,ds)
    @cache
    def col(k):
        v = g(k+d)
        for j in range(2,n):
            if gcd(j,n)==1 and g(k+d*j)!=v:
                return -1
        return v
    for typ,shifts in enumerate([(0,),(e//2,),(e//4,3*e//4)]):
        if n==1 and e>=(12 if typ==2 else 6)*m:
            continue
        initial = None
        # Keep monomials separate, with the original dyadic denominator.
        for b in ([0] if power==1 else [2] if power==2 else range(1,e,2)):
            ks = [(e//2-b-u)%e for u in shifts]
            if n==1:
                val = sum(g(k)+g(k*pow(3,-1,e)%e) for k in ks)%2
            elif typ!=2:
                val = col(ks[0])
                if val<0:
                    break
            else:
                a,c = ks
                val = g(a+d)^g(c+d)
                if any((g(a+d*j)^g(c+d*j))!=val
                       for j in range(2,n) if gcd(j,n)==1):
                    break
            if initial is None:
                initial = val
            elif initial!=val:
                break
        else:
            yield typ


def check(d0):
    last = [30]*3
    tests = hits = 0
    def test(n,d,power,ds):
        nonlocal tests,hits
        tests += 1
        for t in passed(d,n,power,ds):
            last[t] = max(n*power,last[t])
            hits += 1
    b = 32
    while b < 36*d0:
        test(1,d0,b,())
        b *= 2
    for cost,n,ds,scale in odd:
        if cost>8*d0:
            break
        d = d0//gcd(n,d0)
        if d==1:
            continue
        power = 1
        while power*n<=30:
            power *= 2
        if power*cost>8*d:
            continue
        freqs = [scale*a*b for a in ds for b in sf[d]]
        while power*cost<=8*d:
            test(n,d,power,freqs)
            power *= 2
    return d0,last,tests,hits


if __name__=="__main__":
    lines = Path(__file__).with_name("joint-table.txt").read_text().splitlines()
    table = {int(row[0]):list(map(int,row[1:])) for line in lines if line[0].isdigit()
             for row in [line.split()]}
    assert sf.keys()==table.keys()
    tests = hits = 0
    with Pool(4) as pool:
        for d0,last,c,h in pool.imap_unordered(check,sorted(sf,reverse=True)):
            assert last==table[d0], (d0,last,table[d0])
            tests += c
            hits += h
    assert tests==3265560 and hits==11607
    print("Independent rows, candidate pairs, unresolved triples",len(table),tests,hits)
    for t in range(3):
        print("type",t,"last <=30,606,1212",*[sum(row[t]<=m for row in table.values())
                                             for m in (30,606,1212)])
        assert all(row[t]<=max(30,(d+1)*(2 if t==2 else 1))
                   for d,row in table.items() if d>30)
