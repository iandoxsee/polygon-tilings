"""Independent integer checks for reflected-grids.md."""
from math import gcd
from itertools import product
from collections import Counter
def divisors(n):
    return [i for i in range(1,n+1) if n%i==0]
def H(n,t):
    return 2*(t%n)>n
def audit(p,h,a):
    W=p*h
    M=p**(a-1) if a<4 else p*max(i for i in divisors(h) if len(divisors(i))==2)
    N=W*M
    v=divisors(W)
    q=divisors(h)
    tot=Counter()
    inv=pow(p,-1,h)
    A=[0]
    for j in range(1,h):
        A.append(A[-1] ^ (gcd(j,h)==1))
    def unit(z):
        return gcd(z,h)==1
    def D(z):
        return A[(z*inv)%h]
    def B(z):
        return D(2*z)^D(z)
    def U(z):
        return D(z)^D(z-1)
    def V(z):
        return B(z)^unit(2*z+p)
    def compare(t):
        E=sum(H(d,t) for d in v)%2
        F=sum(H(d,t*pow(2,-1,d)) for d in v)%2
        return E,E^F
    def target(r):
        return sum(H(M*d,pow(r,-1,M*d)) for d in v)%2
    def even(t):
        return t+W*(t%2)
    for t in range(W):
        r=1+M*even(t)
        if gcd(r,N)!=1:continue
        s=(-t*pow(r,-1,W))%W
        R=1+M*even(s)
        assert r*R%N==1
        T=(target(r)^target(R), target(r)^target(R)^target(2*r+N)^target(2*R+N))
        e,x=compare(t)
        f,y=compare(-s)
        assert T==(e^f^(gcd(t,W)==1), x^y)
        L=Q=0
        for j in range(1,W+W//2+1):
            if gcd(j,W)==1:
                L ^= (r*j//N +R*j//N)%2
                Q ^= ((2*r+N)*j//N+(2*R+N)*j//N)%2
            if j==W:assert L==0
        assert L==Q
        tot['reflections']+=1
        tot['nonunit_reflections']+=(gcd(t,W)>1)
    Esets={d:set() for d in q}
    for y in range(h):
        if not unit(1+M*y):continue
        g=(y*pow(1+M*y,-1,h))%h
        end=[]
        mid=[]
        for x in range(p):
            t=y+h*((x-y)*pow(h,-1,p)%p)
            T=g+h*((x-g)*pow(h,-1,p)%p)
            e,c=compare(t)
            f,d=compare(T)
            assert e==A[(2*y)%h]^D(2*y-2*x%p)
            assert c==A[(2*y)%h]^A[y]^B(y-x)^((2*x>p) and unit(2*(y-x)+p))
            end.append(e^f^(gcd(t,W)==1))
            mid.append(c^d)
            tot['columns']+=1
        end=[end[(x*pow(2,-1,p))%p] for x in range(p)]
        k=p//2
        for x in range(p-1):
            assert end[x]^end[x+1]==U(2*y-x)^U(2*g-x)^((x==0) and unit(y))
            if x<k:assert mid[x]^mid[x+1]==B(y-x)^B(y-x-1)^B(g-x)^B(g-x-1)
            if x>k:assert mid[x]^mid[x+1]==V(y-x)^V(y-x-1)^V(g-x)^V(g-x-1)
        assert mid[k]^mid[k+1]==B(y-k)^B(y-k-1)^B(g-k)^B(g-k-1)^unit(2*y-1)^unit(2*g-1)
        assert mid[k]^mid[k+1]==V(y-k)^V(y-k-1)^V(g-k)^V(g-k-1)^unit(2*y+1)^unit(2*g+1)
        for d in q:
            f=[]
            for x in range(p):
                t=y+h*((x-y)*pow(h,-1,p)%p)
                f.append(H(p*d,t)^H(p*d,t*pow(2,-1,p*d)))
            for s in [d]+[e for e in q if e!=d]:
                f=[f[x]^f[(x+2*s)%p] for x in range(p)]
                if s==d:Esets[d].update((x-y%d)%p for x in range(p) if f[x])
            assert any(f)
            tot['nonzero_differences']+=1
    for d in q:
        assert len(Esets[d])<=12
        tot['bounded_endpoint_sets']+=1
    return tot
if __name__=='__main__':
    c=Counter()
    for p,h in product([3,5,7,11,13,17,19,23,29,31,37,43,59],[3,5,7,11,13,15,21,33,35,55,105]):
        if gcd(p,h)>1 or p*h>1250:continue
        for a in [2,3]+([4] if len(divisors(h))>2 and any(i>p and len(divisors(i))==2 for i in divisors(h)) else []):
            c.update(audit(p,h,a))
            c['inputs']+=1
    for k in sorted(c):print(k,c[k])
