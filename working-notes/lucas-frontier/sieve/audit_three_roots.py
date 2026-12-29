"""Finite arithmetic checks only. Run with Python 3."""
from math import gcd, isqrt

def mobius_divisors(m):
    ds=[(1,1)]
    for p in range(2,m+1):
        if m%p==0 and all(p%q for q in range(2,isqrt(p)+1)):
            assert m%(p*p)
            ds += [(d*p,-mu) for d,mu in ds]
    return ds

def trace(P,Q,j):
    a,c=2,P
    for _ in range(j):
        a,c=c,P*c-Q*a
    return a

def lucas(P,Q,j):
    # Fast doubling from (U_i,U_{i+1}) to (U_{2i},U_{2i+1}).
    a,c=0,1
    for bit in bin(j)[2:]:
        a,c=a*(2*c-P*a),c*c-Q*a*a
        if bit=='1': a,c=c,P*c-Q*a
    return a

def lehmer(D,T,j):
    assert j%2
    a,c=1,D-T
    for _ in range(j//2):
        a,c=c,(D-2*T)*c-T*T*a
    return a

def product(ds,term):
    num=den=1
    for d,mu in ds:
        if mu==1:
            num*=term(d)
        else:
            den*=term(d)
    assert num%den==0
    return num//den

def run():
    counts=[0,0,0,0]
    for ell,b in [(2,1),(2,2),(2,3),(2,4),(2,5),(3,1),(3,2),(5,1),(7,1),(11,1)]:
        t=ell**b
        Q=t*t
        for P in range(2*t+1,2*t+66):
            if gcd(P,Q)>1 or P*t%2: continue
            D=P*P-4*Q
            extra=ell==2 and any(isqrt(P+j)**2==P+j for j in (2*t,-2*t))
            for m,s in [(5,5),(5,25),(13,13),(17,17),(3,3),(3,9),(7,7),(11,11),
                        (15,5),(15,15),(21,7),(21,21),(35,35),(105,105)]:
                ds=mobius_divisors(m)
                mixed=len(ds)>2
                oddh=not mixed and m%4==3
                if not mixed and ell!=2 and D%m==0: continue
                if oddh and not extra: continue
                V=trace(P,Q,s)
                C=product(ds,lambda d:lucas(P,Q,m*s//d))
                cp,cm=[product(ds,lambda d:lehmer(V+2*T,T,m//d))
                       for T in (t**s,-t**s)]
                assert cp*cm==C and gcd(cp,cm)==1 and C%2==1
                assert isqrt(C)**2!=C,(P,Q,m,s)
                counts[0 if mixed else 1 if not oddh else 2]+=1
                if not oddh:
                    r=sum(mu*(m//d) for d,mu in ds)//4
                    assert V-2*t**s>3*16**r
                    assert (C-V**(4*r))%ell==0
                    assert (cp-V**(2*r))%ell==(cm-V**(2*r))%ell==0
                counts[3]+=1
    print('mixed, even h prime power, odd h extra, total',counts)

if __name__=='__main__': run()
