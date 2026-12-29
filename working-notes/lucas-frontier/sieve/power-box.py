"""Local checks for power-box.md, Python 3.10+ with SymPy.
Evaluate the original characters with the integer Lehmer recurrence.
"""
from itertools import product
from math import gcd,prod
from random import Random
from sympy import divisors, isprime, mobius, n_order, primerange, sqrt_mod
rng=Random(271828)


def field(A,Q,k):
    for R in primerange(151,2000):
        for s in range(4*k,200,4*k):
            l=s*R+1
            if s%R==0 or not isprime(l):
                continue
            u,v=sqrt_mod(A,l),sqrt_mod(A-4*Q,l)
            if u is None or v is None:
                continue
            g=int((u+v)*pow(int(u-v),-1,l)%l)
            zeta=pow(g,s*pow(s,-1,R),l)
            gamma=g*pow(zeta,-1,l)%l
            if zeta!=1 and n_order(gamma,l)%4==0:
                return R,s,l,gamma,zeta
    raise ArithmeticError


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def changes(a):
    r=len(a)
    if r==1:
        return (a[0] if a[0]%2 else a[0]-1,), []
    if max(a)==1:
        return a, [[int(i==j) for i in range(r)] for j in range(r)]
    assert a[0]>1
    c=(a[0]-1,)+a[1:]
    rows=[]
    for i in range(1,r):
        v=[0]*r
        v[0],v[i]=1-a[i],a[0]-1
        rows.append(v)
    rows.extend([[-w,a[0]]+[0]*(r-2) for w in (a[1],a[1]-1)])
    return c,rows


def coset(D,s,R,M):
    d=gcd(D,R-1)
    table={}
    for p in primerange(2,R):
        if (s*M)%p==0:
            continue
        a=table.setdefault(pow(p,(R-1)//d,R),[])
        a.append(p)
        if len(a)==4:
            return a
    return None


def run(A,Q,k):
    R,s,l,gamma,zeta=field(A,Q,k)
    period=l-1
    def chi(v):
        assert v%l
        return pow(v,period//k,l)
    U=[0,1]
    for j in range(2,period+2):
        U.append(((A if j%2 else 1)*U[-1]-Q*U[-2])%l)
    assert U[period:]==[0,1]
    def lift(a,x):
        return a+s*((x-a)*pow(s,-1,R)%R)
    def mon(x,b,m):
        return prod(pow(v,e,m) for v,e in zip(x,b))%m
    singles=multi=proper=avg=0
    for M in [1,2,3,5,6,9,15,25]:
        if pow(gamma,2*M,l)==1:
            continue
        ds=[(d,int(mobius(M//d))) for d in divisors(M) if mobius(M//d)]
        def cyclo(v):
            return prod(pow(pow(v,d,l)-1,e,l) for d,e in ds)%l
        for a in [(1,),(2,),(3,),(6,),(16,),(10**20+1,),(1,1),(2,1),
                  (3,4),(4,6),(3,1,5),(2,3,1,4),(111111112,303030303)]:
            c,vs=changes(a)
            h=len(vs)
            Ds=[dot(c,v) for v in vs]
            D=prod(Ds) if h else c[0]
            ab=list(product(*[(i-1,i) for i in a]))
            if h:
                assert min(Ds)>0
                assert [b for b in ab if all(dot(v,b) for v in vs)]==[c]
            reps=coset(D,s,R,M)
            if reps is None:
                continue
            t,T,W1,W2=reps
            lam=T*pow(t,-1,R)%R
            roots=[next(i for i in range(1,R) if pow(i,d,R)==lam) for d in Ds]
            masks=list(product([0,1],repeat=h))
            H={pow(i,gcd(R-1,*c),R) for i in range(1,R)}
            assert {z*W1*pow(W2,-1,R)%R for z in H}==H
            for _ in range(10):
                u=[rng.choice([i for i in range(1,s) if gcd(i,s)==1]) for _ in a]
                x=[rng.randrange(1,R) for _ in a]
                z=mon(x,c,R)
                G=pow(gamma,mon(u,c,s),l)
                assert z in H
                def raw(xx):
                    p=[lift(i,j) for i,j in zip(u,xx)]
                    return prod(pow(U[mon(p,b,period)*d%period],
                                    e*(-1)**(sum(a)-sum(b)),l)
                                for b in ab for d,e in ds)%l
                eps=(-1)**(sum(a)-sum(c))
                left=right=1
                if h:
                    for mask in masks:
                        xx=[X*prod(pow(w,v[i],R) for w,v,m in zip(roots,vs,mask) if m)%R
                            for i,X in enumerate(x)]
                        e=(-1)**(h-sum(mask))
                        left=left*pow(raw(xx),eps*e,l)%l
                        zz=z*pow(lam,sum(mask),R)%R
                        assert zz==mon(xx,c,R)
                        right=right*pow(cyclo(G*pow(zeta,zz,l)),e,l)%l
                    multi+=1
                else:
                    left=pow(raw(x),eps,l)*pow(raw([-x[0]]),-eps,l)%l
                    right=cyclo(G*pow(zeta,z,l))*pow(cyclo(G*pow(zeta,-z,l)),-1,l)%l
                    singles+=1
                assert chi(left)==chi(right)
                proper+=int(len(H)<R-1)
                for w in (W1,W2):
                    v=z*pow(t**h*w,-1,R)%R
                    for j in range(h+1):
                        assert z*pow(lam,j,R)%R==v*w*t**(h-j)*T**j%R
                        avg+=1
    return singles,multi,proper,avg


if __name__=='__main__':
    assert __debug__
    ans=[run(A,Q,k) for A,Q in [(4,-1),(1,-1),(1,2),(9,1),(-3,2),(5,-2)]
         for k in (2,3,4)]
    print('Reflections, mixed differences, proper subgroup samples, cleared scales:')
    print(*map(sum,zip(*ans)))
