"""Exact finite diagnostics for missing-characters.md. No external packages."""
from math import isqrt
from itertools import count

def prime(x):
    return x>1 and all(x%i for i in range(2,isqrt(x)+1))

def prime1(m):
    return next(x for x in count(m+1,m) if prime(x))

def root(r,p):
    # Primitive pth root, p prime, in F_r.
    return next(z for a in range(2,r) if (z:=pow(a,(r-1)//p,r))!=1)

def rows(q):
    a=list(range(3,isqrt(q)+1,2))[::-1]
    p=[(q+i-1)//i for i in a]
    return a,p,[[i*j//q%2 for j in p] for i in a]

def E(x,a,r):
    return pow(x,(1-a)//2,r)*(1-pow(x,a,r))*pow(1-x,-1,r)%r

def check():
    pivots=norms=convs=0
    for q in range(7,5000,4):
        if not prime(q):continue
        labels,piv,table=rows(q)
        for i,a in enumerate(labels):
            assert table[i][:i+1]==[0]*i+[1]
            assert piv[i]==next(j for j in range(1,(q+1)//2) if a*j//q%2)
            pivots+=1
        if q>100:continue
        ell=prime1(4*q)
        r=prime1(2*q*ell)
        z=root(r,q)
        w=root(r,ell)
        u=root(ell,q)
        d=(q-1)//2
        t=next(t for t in range(2,q) if len({min(pow(t,j,q),q-pow(t,j,q)) for j in range(d)})==d)
        for a in range(3,min(19,q),2):
            factors=[1,1]
            for b in range(1,ell):
                index=int(pow(b,(ell-1)//2,ell)==ell-1)
                factors[index]=factors[index]*E(z*pow(w,b,r)%r,a,r)%r
            assert factors[0]*factors[1]%r==1
            norms+=1
            # At sigma^j P the chosen primitive root reduces to the
            # inverse action on u, so b[-j] tests sigma^j E at P.
            b=[int(pow(E(pow(u,pow(t,-j,q),ell),a,ell),(ell-1)//2,ell)==ell-1)
               for j in range(d)]
            for h in range(20):
                e=[(j*j+3*j*h+h)%7<3 for j in range(d)]
                v=1
                for j in range(d):
                    if e[j]:
                        v=v*E(pow(u,pow(t,j,q),ell),a,ell)%ell
                assert sum(e[j]*b[-j] for j in range(d))%2==int(pow(v,(ell-1)//2,ell)==ell-1)
                convs+=1
    print('Independent pivots',pivots,'finite norm identities',norms,'convolutions',convs)

if __name__=='__main__':
    assert __debug__
    check()
