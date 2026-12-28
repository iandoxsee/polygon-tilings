"""Exact checks of the prime level argument and optional appendix. Python 3.10+, standard library."""
from math import gcd, isqrt, factorial
from fractions import Fraction as Q
from functools import lru_cache

if not __debug__:
    raise ValueError("Assertions required")

def primes(bound):
    return [p for p in range(3,bound+1,2) if all(p%t for t in range(2,isqrt(p)+1))]

@lru_cache(maxsize=16384)
def s(x,n):
    # Sawtooth definition for coprime x,n.
    assert gcd(x,n)==1
    return Q(sum((2*i-n)*(2*((x*i)%n)-n) for i in range(1,n)),4*n*n)

def val(z):
    def v(i):
        assert i
        return (i&(-i)).bit_length()-1
    return v(z.numerator)-v(z.denominator)

def m4(z): return z.numerator*pow(z.denominator,-1,4)%4

def units():
    count=0
    for p in primes(509):
        h=(p+1)//2
        D=[0]+[p*s(i,p) for i in range(1,p)]
        J=[D[i]-D[i*h%p] for i in range(p)]
        e=int(p%8 in (3,5))
        assert J[1]==Q(p*p-1,24)
        assert J[1]==-J[2]
        assert len({m4(z) for z in J[1:]})==2
        for x in range(1,p):
            assert m4(J[x])%2==e
            assert J[-x]==-J[x] and J[pow(x,-1,p)]==-J[2*x%p]
            if x!=1:
                assert J[x]+J[pow(x,-1,p)]+J[x-1]-J[(1-pow(x,-1,p))%p]==0
            count+=1
    print("Prime levels",len(primes(509)),"through 509, exact unit positions",count)

def path(a,c):
    # Produce a path from infinity by constructing its predecessors.
    seq=[(a,c)]
    while c>1:
        h=pow(-a,-1,c)
        a,c=(a*h+1)//c,h
        seq.append((a,c))
    out=[(1,0)]
    for b,d in reversed(seq):
        a,c=out[-1]
        assert a*d-b*c==1
        if a%2 and b%2:out.append((a+b,c+d))
        out.append((b,d))
    return out

def check_path(P,p,halved=False):
    a,C=P[-1]
    k=len(P)-1
    assert k%2==0 and C%p==0
    y=Q(0)
    unit_edges=0
    for ((u,v),(w,z)) in zip(P,P[1:]):
        assert u*z-v*w==1 and ((v+z if halved else u+w)%2==1)
        if v%p and z%p:
            y+=p*s(v*pow(z,-1,p)%p,p)
            unit_edges+=1
    assert unit_edges%2==0
    b=0
    for i in range(1,k):
        u,v=P[i-1]
        w,z=P[i+1]
        bi=u*z-v*w
        assert (u+w,v+z)==tuple(t*bi for t in P[i])
        if P[i][1]%p:b+=bi
    A=s(a,C//p)-p*s(a,C)
    assert y==p*A+Q(p*(p-1)*(k-1),4)-Q(p*p-1,12)*b
    return y,-12*A

def paths():
    checks=obstructions=neg=0
    for p in [7,17,23,31,41,47,73,89,97,113]:
        seen=False
        for i in range(1,9):
            C=2*p*i
            for j in (-5,-3,-1,1,2,3,4,7):
                a=1+2*p*j
                if gcd(a,C)!=1:continue
                d=pow(a,-1,C*2*p)
                b=(a*d-1)//C
                assert a*d-b*C==1 and d%(2*p)==1 and b%(2*p)==0
                P=path(a,C)
                H=[(x,2*y) if x%2 else (x//2,y) for x,y in P]
                Y,R=check_path(P,p)
                Z,T=check_path(H,p,True)
                assert R.denominator==T.denominator==1
                assert int(R-T)%16==(4*m4(Y-Z))%16
                if int(R-T)%16:seen=True
                checks+=1
                neg+=int(a<0)
        obstructions+=int(seen)
    print("Path pairs",checks,"including",neg,"negative endpoints and",obstructions,
          "levels with explicit R obstruction in this sample")

def eta():
    # Directly multiply factors of V, cube V and solve W^2=V^3 recursively.
    N=48
    def times(x,y):
        return [sum(x[i]*y[k-i] for i in range(k+1)) for k in range(N+1)]
    for p in (7,17,23,31,41,47,73):
        v=[1]+[0]*N
        for i in range(1,N+1):
            for k in range(N,i*p-1,-1):v[k]+=v[k-p*i]
            for _ in range(p):
                for k in range(i,N+1):v[k]-=v[k-i]
        z=times(times(v,v),v)
        assert z[1]==-3*p
        w=[Q(1)]
        for k in range(1,N+1):
            x=(Q(z[k])-sum(w[i]*w[k-i] for i in range(1,k)))/2
            assert val(x)==-k-val(factorial(k))
            w.append(x)
        assert times(w,w)==z
    print("Power-series coefficient valuations",7*N)

def operators():
    # Laurent polynomials on a formal infinite line, XOR as addition.
    zero={0}
    def P(f):return {i+1 for i in f}^{i-1 for i in f}
    def S(f):return {2*i for i in f}
    def iterate(f,x,n):
        for _ in range(n): x=f(x)
        return x
    def poly(x,degrees):
        y=set()
        for d in degrees:y^=iterate(P,x,d)
        return y
    def spread(*nums):return {i for x in nums for i in (x,-x)}
    A=poly(zero,[0,1,3])
    assert poly(A,[1,2,3,5])==poly(zero,[1,8])
    H=P(zero)
    G=H^P(P(H))^S(H)
    assert poly(G,[1,2,3,5])^H^S(S(S(H)))==spread(2,3,4,5,7)
    # For twice odd indices lambda records whether the constant function
    # occurs in a delta expansion. P kills constants, S fixes them.
    for R,e in [(1,0),(0,1),(1,1)]:
        H=(zero if R else set())^({0,-1} if e else set())
        G=H^P(P(H))^S(H)^(zero if R else set())
        obstruction=G^P(G)^H^S(S(H))^(iterate(P,zero,4) if R else set())
        assert obstruction==((zero^spread(2,3,4) if R else set())^(spread(3) if e else set()))
        # Constant component of H=R, G=R, obstruction=R.
    print("Formal Laurent polynomial eliminations passed")

if __name__=="__main__":
    units()
    paths()
    eta()
    operators()
