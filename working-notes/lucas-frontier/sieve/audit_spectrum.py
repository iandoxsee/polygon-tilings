"""Direct floor sums, inverse bits and binary polynomial arithmetic. Requires SymPy."""
from math import gcd,prod
from sympy import divisors, factorint, cyclotomic_poly, Poly, symbols
from functools import lru_cache

X=symbols("X")


@lru_cache(None)
def phi(s):
    return Poly(cyclotomic_poly(s,X),X,modulus=2)


def evaluate(s,values):
    return Poly.from_list(list(reversed(values)),X,modulus=2)%phi(s)


def expected(s,t,double,even):
    # z = X^(1/4), or X^(1/2) for the first of the two combined bits
    out=Poly(0,X,modulus=2)
    for w in divisors(t):
        for a in ([4,8] if even else [2,4] if double else [4]):
            v=pow(a*w,-1,s)
            out+=Poly(1+X**v,X,modulus=2).invert(phi(s))
    if not double and t==1:out+=Poly(1,X,modulus=2)
    return out%phi(s)


def real(n,m,k,r):
    # Filter by m. The second term uses the actual sine denominator.
    return sum((r*j//n)+(r*j//m+j//m if n!=m else 0)
               for j in range(1,k+1) if gcd(j,m)==1)%2


def target(n,m,r):
    return sum(2*pow(r,-1,n//w)>n//w for w in divisors(prod(factorint(m))))%2


def check(n,s,paired):
    primes=factorint(n)
    q=max(primes)
    m=n//q if paired else n
    assert n%(s*s)==0 and (not paired or s%q)
    t=prod(p for p in factorint(m) if p>2 and s%p)
    b=s*prod(p for p in primes if s%p)
    bits=0
    for half in ([False,True] if n%2 else [False]):
        ref=[]
        double=half or n%2==0
        rows=[]
        for u in range(s):
            r=1+2*u*(n//s)
            slopes=[r,2*r+n] if half else [r]
            rows.append(slopes)
            ref.append(sum(target(n,m,r0) for r0 in slopes)%2)
        got=evaluate(s,ref)
        assert got==expected(s,t,double,n%2==0),(n,s,m,half,got,expected(s,t,double,n%2==0))
        if t==1:assert got.degree()>0,(n,s,m,half)
        if len(factorint(t))==1:
            assert got.is_zero == (t%s==1 or (double and t%s==s-1)),(s,t,double)
        ks=list(range(b//2 if half else 0,(n+1)//2,b))
        for k in sorted(set(ks[:4]+ks[len(ks)//2:len(ks)//2+1]+ks[-4:])):
            vals=[sum(real(n,m,k,r0) for r0 in slopes)%2 for slopes in rows]
            vals=[v^vals[0] for v in vals]
            if t>1:assert not any(vals),(n,m,k,s,vals)
            for u,v in enumerate(vals):assert v==vals[gcd(u,s)%s],(n,m,k,s,u,v,vals)
            bits+=s
    return bits


if __name__=='__main__':
    cases=set()
    for n in range(1,3001):
        if n%4==2 or len(factorint(n))<2:continue
        for s in divisors(n):
            if s<5 or s%2==0 or n%(s*s):continue
            q=max(factorint(n))
            cases.add((n,s,False))
            if s%q==0:continue
            # Include forced extra comparisons even outside the old-prime condition.
            cases.add((n,s,True))
    cases.update([(25*101,5,True),(4*25*101,5,False),(5**2*7**2*11,35,False),
                  (15**2*11**2,15,True),(5**4*7,25,True),(9**2*5**2,9,False),
                  (4*5**2*7**2,35,False),(5**2*3*7*11,5,False)])
    for paired in (False,True):
        tested=[check(n,s,pair) for n,s,pair in sorted(cases) if paired==pair]
        print('extra level' if paired else 'one level',len(tested),'cases,',sum(tested),'comparisons')
