"""Finite steps of §§4–5 and an independent small-prime check of the strip."""
from fractions import Fraction
from math import isqrt

if not __debug__:
    raise SystemExit("Run without -O")

def check_seven():
    count=0
    for start in range(7):
        for step in range(1,7):
            for delta in [-1,1]:
                for jump in [3,4]:
                    bits=set()
                    for k in range(7):
                        c=(start+step*k)%7
                        r=(1+delta*c)*pow(step,-1,7)%7
                        if c and r:
                            bits.add((int(c not in (1,2,4))+(k>=jump)+k+r)%2)
                    assert bits=={0,1}
                    count+=1
    assert count==168

def check_five():
    cuts=lambda a:[Fraction(5*i,2*a) for i in range(1,2*a,2) if 5*i<2*a]
    A=[2,4,10,20]
    grid=sorted({Fraction(0),Fraction(1)}|{s for a in A for s in cuts(a)})
    hits=[]
    for q in (31,39):
        for lo,hi in zip(grid,grid[1:]):
            y=(lo+hi)/2
            if all(sum(int(s*q)%5%2==0 for s in cuts(a) if s<y)%2==
                   min(a%5,-a%5)%2 for a in A):
                hits.append((q,lo,hi))
    assert hits==[(39,Fraction(7,8),1)]
    assert all(sum(1 for j in range(1,m,2) if 5*j<m)%2!=
               min(m%5,-m%5)%2 for m in [4,8,12,16])

check_seven()
check_five()
print('Both proof tables verified')


# Directly check the necessary condition (1) and the zero p-multiple
# masks (5) in the odd case at five. This part is a regression test.
primes=[n for n in range(5,251,2) if all(n%i for i in range(2,isqrt(n)+1))]
pairs=prefixes=0
for index,p in enumerate(primes):
    for q in primes[index+1:]:
        n=p*q
        pairs+=1
        entries=[j for j in range(1,q) if j%p]
        live=set(range(1,len(entries)+1))
        prefixes+=len(live)
        for r in range(1,2*n,2):
            if r%p==0 or r%q==0:
                continue
            value=0
            for i,j in enumerate(entries,1):
                value^=(r*j//n ^ r//p)%2
                if value: live.discard(i)
            if not live:break
        if p==5 and live:
            for a in range(1,q):
                value=0
                for i,j in enumerate(entries,1):
                    value^=min(a*j%q,-a*j%q)%2
                    if i%2 and value:live.discard(i)
        assert not live,(p,q,live)
print(pairs,'pairs,',prefixes,'distinct prefixes checked')
