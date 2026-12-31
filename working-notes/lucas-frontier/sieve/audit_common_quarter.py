"""Independent finite examples for common-quarter.md and dyadic-budget.md.
Python 3.10+, standard library. Research with extensive use of Astra 6.3.
"""
from math import gcd, isqrt
import sys
from functools import cache
from collections import Counter

@cache
def factors(n):
    assert n>0
    p=2
    out={}
    while p*p<=n:
        while n%p==0:
            out[p]=out.get(p,0)+1
            n//=p
        p=3 if p==2 else p+2
    if n>1:out[n]=1
    return out

def kernel(n):
    d=1
    for p,e in factors(n).items():
        if p!=2 and e%2:d*=p
    return d

def family(P,Q):
    if not P*Q or gcd(P,Q)>1 or P*P<=4*Q:return None
    if P%4==0 and Q>0:return 'positive',kernel(Q)
    if P%4==2 and Q<0:
        A=(P//2)**2-Q
        return ('negative' if Q%4==1 else 'four only'),kernel(A)*kernel(-Q)
    return None

def val(n):return (n&-n).bit_length()-1

def budget(a,m,d):
    if a<4 or m==1:return False
    w=max(val(p-1) for p in factors(m))
    return 2+sum(2**(val(p*p-1)-3+w) for p in factors(d) if m%p)<=2**(a-3)

@cache
def turns(m,d):
    # Find one test. Trying only small u and x is sufficient for positive results.
    if m<=3:return False
    shifts=[1,2]
    for l in factors(d):
        if m%l:shifts += [b*l for b in shifts]
    J=[j for j in range(m//4+1,m//2+1) if gcd(j,m)==1]
    for u in range(3,20,2):
        if gcd(u,m)==1:
            for x in range(1,min(m,9)):
                if sum(u*x*s*j//m-x*s*j//m for j in J for s in shifts)%2:return True
    return False

def check(P,Q,limit,tally):
    row=family(P,Q)
    if not row:return
    name,d=row
    U=[0,1]
    for n in range(2,limit+1):
        U.append(P*U[-1]-Q*U[-2])
        if n<13 or (name=='four only' and n%4):continue
        a=val(n)
        m=n>>a
        if m%d==0 and (name!='four only' or m>3):kind='progression'
        elif name!='four only' and budget(a,m,d):kind='budget'
        elif turns(m,d):kind='missing'
        else:continue
        w=abs(U[n])
        assert w
        for z in [P*P-4*Q]+[U[n//p] for p in factors(n)]:
            while (g:=gcd(w,z))>1:w//=g
        assert isqrt(w)**2!=w,(P,Q,n,d)
        tally[name,kind]+=1

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    totals=Counter()
    for P in range(2,1001,2):
        for Q in range(-999,1000,2):
            row=family(P,Q)
            if row:
                name,d=row
                totals[name,'all']+=2
                if d>1:totals[name,'D>1']+=2
    print('Signed coefficient rows (can overlap earlier results)',totals)
    tally=Counter()
    for P in range(2,37,2):
        for Q in range(-39,40,2):
            check(P,Q,640,tally)
    print('Positive P checks',sum(tally.values()),tally)
    if len(sys.argv)>1:
        import csv
        counts=Counter()
        with open(sys.argv[1]) as f:
            rows=csv.reader(f)
            axis=list(map(int,next(rows)[1:]))
            for row in rows:
                for Q,tag in zip(axis,row[1:],strict=True):
                    if tag=='X':
                        r=family(int(row[0]),Q)
                        if r:counts[r[0]]+=1
        print('Of the census pairs classified X',counts)
