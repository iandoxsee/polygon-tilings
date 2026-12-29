"""A second check with no imports from the main computation.
Column elimination uses the unreduced floors and reference evaluated with
a representative of q modulo 2h. The separate cutoff test uses actual primes.
"""
from math import gcd,isqrt
from itertools import combinations

def prime(n):
    return n>1 and all(n%i for i in range(2,isqrt(n)+1))

def subs(n):
    D=[1]
    for j in range(2,isqrt(n)+1):
        if n%j==0:
            D.append(j)
            if j*j!=n:D.append(n//j)
    if n>1:D.append(n)
    return sorted(D)

def raw_goal(d,b,q,r):
    return sum((2*pow(x,-1,v*q)>v*q)
               for x in (b,b*r) for v in subs(d))%2

def audit(p,s):
    m=p*s
    U=[i for i in range(1,m) if gcd(i,m)==1]
    rows=[(d,t) for d in (p,s,m) for t in range(2,2*d,2) if gcd(t+1,d)==1]
    # Evaluate the positive orientation and use u=1+t as the common coordinate.
    targets=[]
    for L in U+[0,-1]:
        h=m*(L or 1) if L>=0 else m
        q=2*h+(-1 if L<0 else 1)
        targets.append(sum(raw_goal(d,h//d,q,1+q*(t if L>=0 else 2*d-t))<<i
                           for i,(d,t) in enumerate(rows)))
    # Direct column construction using an increment at a = d - (t*j mod d).
    # Store all a for each j as separate column words.
    columns=[]
    for j in U:
        mask=[0]*m
        start=0
        for i,(d,t) in enumerate(rows):
            start|=((t*j//d+(t+1)*j//d+j//d)%2)<<i
            for a in range(m):
                if a%d+t*j%d>=d:mask[a]|=1<<i
        columns.append([start^x for x in mask])
    for a in range(m):
        basis={}
        def reduce(x):
            while x and x.bit_length() in basis:x^=basis[x.bit_length()]
            return x
        for col in columns:
            x=reduce(col[a])
            if x:basis[x.bit_length()]=x
        for l,t in zip(U+[0,-1],targets):
            if not reduce(t):yield a,l

def spot(h,q):
    # Original signs and both uncombined symbols at all cutoffs.
    e=1 if q%h==1 else -1
    assert q%h==e%h and prime(q)
    count=0
    for d in subs(h)[1:]:
        b=h//d
        for t in range(2,2*d,2):
            r=1+t*q
            if gcd(d,r)>1:continue
            J=lambda n:sum(2*pow(x,-1,v)>v for v in subs(n) for x in (b,b*r))%2
            assert J(d*q)^J(d)==raw_goal(d,b,q,r)
            true=0
            for k in range(h*q//2+1):
                if gcd(k,h*q)==1:true^=(r*k//(d*q)+k//(d*q)+r*k//d+k//d)%2
                a=k//q
                y=(k if e==1 else -k-1)%(2*h)
                u=r%d
                pred=sum(((u-1)*j+a)//d+u*j//d+j//d+a//d for j in range(min(a,y)+1,max(a,y)+1)
                         if gcd(j,h)==1)%2
                assert pred==true,(h,q,d,t,k)
                count+=1
    return count

if __name__=='__main__':
    print('cutoff tests',sum(spot(h,q) for h,q in [(15,29),(15,31),(21,41),(21,43),(105,211)]))
    for p,s in combinations([i for i in range(3,101,2) if prime(i)],2):
        if p*s<=300:
            missing=list(audit(p,s))
            print(p,s,missing,flush=True)
