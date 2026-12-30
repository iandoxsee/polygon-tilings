"""Check the edge equations with polynomial traces and brute-force bits.
Uses the stride selection from audit_edge_support for matched comparisons.
Ian Doxsee used Astra 6.3 extensively."""
from audit_edge_support import test, sign, wedge
from sympy import factorint
from math import gcd
from itertools import product

def order(a,n):
    x=a%n;d=1
    while x not in (1,n-1):
        x=x*a%n
        d+=1
    return d

def verify(n,factors,extra=()):
    units=sum(1<<j for j in range(1,n//2+1) if gcd(j,n)==1)
    mask=(1<<n)-1
    def rot(x,j):
        j%=n
        return ((x<<j)&mask)^(x>>(n-j))
    r=order(2,n);a=sign(n,r)
    for t in range(3):
        A=0
        for j in range(1,n,2):
            if t==0:A^=1<<((1+2*j)%n)
            if t==1:A^=(1<<((1+3*j)%n))^(1<<((2+3*j)%n))
        if t==2:A=(1<<1)|(1<<(n-1))
        idx=[i for i in range(n) if A>>i&1]
        assert all(A>>(-i%n)&1 for i in idx)
        if t!=2:
            s=rot(A,1)^rot(A,-1)^(A if t else 0)
            assert s^1 in (0,mask)
        dual=0
        for i in idx:dual^=rot(units,-i)
        for b in {1,a if wedge(n,factors) else gcd(8*a,r)}.union(extra):
            v=pow(4,b,n);d=order(v,n)
            possible=[(1<<(d-1))-1]
            if d%2==0:
                possible.append(sum(1<<(i-1) for i in range(1,d,2)))
            for p in factors:
                m=n//p
                if pow(2,(p-1)//2,p)==1 or order(p,m)%2==0:continue
                z=order(v,m)
                if order(pow(2,b,m),m)==z or d//z%2:continue
                possible.append(sum(1<<(i-1) for i in range(z,d,2*z)))
            allowed={0}
            for row in possible:allowed|={u^row for u in allowed}
            x=v;row=0
            for i in range(1,d):
                trace=sum((dual>>(j*x%n))&1 for j in idx)%2
                row|=trace<<(i-1)
                x=x*v%n
            assert bool(test(n,factors,t,b))==(row not in allowed),(n,t,b)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    count=0
    for n in range(35,1201,2):
        p=factorint(n)
        if 3 not in p and len(p)>1 and max(p.values())==1:
            verify(n,p)
            count+=1
    print('Verified',count,'supports')
