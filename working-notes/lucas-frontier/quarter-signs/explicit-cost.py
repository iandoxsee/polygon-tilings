"""Exact conditional emptiness certificate. Python 3.10+, no optimization (-O)."""
from fractions import Fraction as Fr
from functools import cache
from math import gcd, isqrt, prod
import sys
if not __debug__:
    raise ValueError("Assertions must remain enabled")
C = int(sys.argv[1]) if __name__ == '__main__' and len(sys.argv) == 2 else 8
assert 0 <= C <= 8
low, up = Fr(693,1000), Fr(694,1000)
# Rigorous inequalities via exp. Tail after term 40 bounded by twice term 41.
def bounds(x):
    assert 0 <= x <= 20
    t = total = Fr(1)
    for j in range(1,41):
        t *= x / j
        total += t
    return total,total+2*t*x/41
def cap(x):
    return int(bounds(x)[1])
assert bounds(low)[1]<2<bounds(up)[0]
assert bounds(Fr(1792,1000))[0]>6
assert bounds(Fr(11,10))[0]>3 and bounds(Fr(9))[0]>5005
primes = [p for p in range(2,5000) if all(p%d for d in range(2,isqrt(p)+1))]
# If the last peeled prime is >=13 then the remaining length t is >=12*pi(p).
for j,p in enumerate(primes,1):
    if 13<=p<200:
        # If the list runs short, complete using the last prime as a lower bound.
        assert sum(Fr(1,primes[min(i,len(primes)-1)])
                   for i in range(j-1,j-1+12*j)) <= Fr(4,5)
for p,t in [(3,4),(5,11),(7,25),(11,48)]:
    i = primes.index(p)
    assert sum(Fr(1,x) for x in primes[i:i+t])<=Fr(4,5)
    assert prod(primes[:i+1])**12<=3**12*prod(primes[i+1:i+t+1])
    assert prod(primes[i+1:i+t+1])>=5005
if __name__ == '__main__':
    print('Peeling checks passed, C =',C,flush=True)
@cache
def factors(n):
    out=[]
    r=n
    for p in primes:
        if p*p>r:break
        if r%p==0:
            out.append(p)
            while r%p==0:r//=p
    if r>1:out.append(r)
    return out
def height(n):
    m=gcd(n,2); k=n//m
    L=[p for p in factors(n) if p!=2]
    if sum(Fr(1,p) for p in L)>Fr(4,5):
        return 0
    A=Fr(11*k,12)-sum(k//p for p in L)-6
    assert A>=Fr(k,9) and A>=Fr(13,4)
    B=(3+len(L)+m-1)*up
    if n==42:
        A+=1
        B=3*up+Fr(1792,1000)
    return (Fr(23*C,12)+B)/A
def test(n,P,Q):
    # Remove all earlier terms and discriminant by repeated gcd.
    a,b=0,1
    prior=abs(P*P-4*Q)
    for _ in range(1,n):
        a,b=b,P*b-Q*a
        prior*=abs(a)
    t=abs(b)
    assert t and prior
    while (g:=gcd(t,prior))>1:
        t//=g
    return isqrt(t)**2!=t
def check(n,H):
    pm,qm=cap(H)*2+1,cap(2*H)
    trials=0
    for p in range(1,pm+1):
        for q in range(-qm,qm+1):
            if q==0 or gcd(p,q)>1 or (q==1 and p<=2):continue
            assert test(n,p,q),(n,p,q)
            trials+=1
    return trials,pm,qm
if __name__ == '__main__':
    trials=0
    seen=[]
    for n in range(31,2*5005):
        if n//gcd(n,2)>=5005:continue
        H=height(n)
        if H<low/2:continue
        count,p,q=check(n,H)
        if count>10000:
            print('n',n,'P <=',p,'|Q| <=',q,'pairs',count,flush=True)
        trials+=count
        seen.append(n)
    print('Indices checked',len(seen),'largest',max(seen,default=0))
    print('Positive-P triples checked',trials)
    print('Odd-multiplicity failures',0)
