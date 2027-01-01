"""Multiplicity-one check on the height region of explicit-cost.py. No floating point."""
import runpy
from pathlib import Path
from math import gcd, lcm, isqrt, prod
from functools import cache
from collections import Counter
data = runpy.run_path(str(Path(__file__).with_name('explicit-cost.py')))
height, low, bounds, cap = (data[s] for s in ('height','low','bounds','cap'))
assert data['C'] == 8 and __debug__
stats = Counter()

def prime(t):
    return t>=2 and all(t%d for d in range(2,isqrt(t)+1))

@cache
def primes(n,b):
    # All possible prime divisors below 2^b by the order law.
    out=[]
    for i in range(1,(1<<b)//n+2):
        for p in (i*n-1,i*n+1):
            if p < (1<<b) and prime(p):
                out.append(p)
    return tuple(out),prod(out)

def cube(x):
    t=1<<((x.bit_length()+2)//3)
    while True:
        v=(2*t+x//(t*t))//3
        if v>=t: return t*t*t==x
        t=v

def simple(n,R):
    # A powerful nonsquare noncube has at least five prime factors
    # counted with multiplicity. Remove only known repeated primes.
    while True:
        if isqrt(R)**2==R or cube(R):
            return False
        b=(R.bit_length()+4)//5
        candidates,M=primes(n,b)
        common=gcd(M,R)
        if common==1:
            stats['fifth-power certificate']+=1
            return True
        if gcd(common,R//common)<common:
            stats['small prime once']+=1
            return True
        for p in candidates:
            if common%p==0:
                stats['removed repeated prime']+=1
                while R%p==0: R//=p

def scan(n,H):
    upper=bounds(H)[1]
    v=1024
    u=int(upper*v)+1
    qm=cap(2*H)
    indices=[n//r for r in range(2,n+1) if n%r==0 and prime(r)]
    for p in range(1,2*cap(H)+2):
        # A pair in the height region satisfies p <= 2*u/v,
        # (u/v)^2 - p*(u/v) + q >= 0, and |q| <= qm.
        if p*v>2*u: continue
        qlo=max(-qm,-((u*u-p*u*v)//(v*v)))
        for q in range(qlo,qm+1):
            if q==0 or gcd(p,q)!=1 or (q==1 and p<=2): continue
            seq=[0,1]
            for _ in range(1,n):
                seq.append(p*seq[-1]-q*seq[-2])
            old=lcm(*(seq[i] for i in indices))
            R,rem=divmod(abs(seq[n]),old)
            assert rem==0 and R
            while (d:=gcd(n,R))>1: R//=d
            stats['triples']+=1
            assert simple(n,R),(p,q,n,R)

for n in range(31,10010):
    if n//gcd(n,2)>=5005:continue
    H=height(n)
    if H<low/2:continue
    start=stats['triples']
    scan(n,H)
    stats['indices']+=1
    if stats['triples']-start>10000: print(n,stats['triples']-start,flush=True)
print(dict(stats))
print("No multiplicity-one failures in these height regions.")
