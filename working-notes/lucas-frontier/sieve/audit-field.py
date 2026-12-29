"""Exact integer polynomial checks for rotation-cube.md. Python 3.10+, SymPy.

Run inside the folder with the drafts. No search for large witnesses.
"""
from collections import Counter
from math import gcd, prod
from sympy import (Poly, ZZ, cyclotomic_poly, divisors, invert, mobius,
                   primerange, resultant, symbols)

x,z,y=symbols('x z y')


def factors(M,A,Q):
    # y=Qg, X=Q(g*z + (g*z)^(-1)) and z ranges over primitive Mth roots.
    # Product over z is invariant under replacing y by A−2Q−y.
    f=resultant(cyclotomic_poly(M,z),x*z-y*z*z-(A-2*Q-y),z)
    B=Poly(f,y,domain=ZZ[x]).rem(Poly(y*y-(A-2*Q)*y+Q*Q,y,domain=ZZ[x]))
    assert B.degree()==0
    p=Poly(B.as_expr(),x,domain=ZZ)
    c,fac=p.factor_list()
    assert abs(c)==1 and all(e==1 for _,e in fac)
    return [g for g,e in fac]


def normalized(j,Q,f):
    # P_((j-1)/2) modulo a monic minimal polynomial f of the scaled trace.
    assert j>0 and j%2
    a=Poly(1,x,domain=ZZ)
    if j==1:
        return a
    b=Poly(x+Q,x,domain=ZZ).rem(f)
    for _ in range(1,j//2):
        a,b=b,(b*x-a*(Q*Q)).rem(f)
    return b


def homogeneous(M,d,A,Q):
    # From the independent integer Lehmer recurrence. For even indices
    # renormalization cancels since the Möbius weights sum to zero.
    n=M*d
    W=[0,1]
    for j in range(2,n+1):
        W.append((A if j%2 else 1)*W[-1]-Q*W[-2])
    num=prod(W[j] for j in divisors(n) if mobius(n//j)==1)
    den=prod(W[j] for j in divisors(n) if mobius(n//j)==-1)
    q,r=divmod(num,den)
    assert not r
    return q


if __name__=="__main__":
    assert __debug__
    stats=Counter()
    for A,Q in [(1,2),(2,3),(3,4),(4,5),(5,7),(9,7),(1,7),(1,3)]:
        assert 0<A<4*Q and gcd(A,Q)==1
        for M in range(3,14):
            fs=factors(M,A,Q)
            stats['split trace polynomial']+=int(len(fs)>1)
            for f in fs:
                def red(u):
                    return Poly(u.rem(f).as_expr(),x,modulus=4)
                a,b=Poly(1,x),Poly(x+Q,x)
                if Q%2==0:
                    y0=Poly(1,x)
                    for _ in range(2*M):
                        y0=(y0*x).rem(f)
                    assert red(y0)==red(a)
                else:
                    c=(A*pow(Q,-1,4)-2)%4
                    u,v=1,0
                    for e in range(1,17):
                        u,v=(-v)%4,(u+c*v)%4
                        if (u,v)==(1,0):
                            break
                    assert (u,v)==(1,0)
                    a0,b0=a,b
                    for _ in range(4*e*M):
                        a,b=b,(x*b-Q*Q*a).rem(f)
                    assert red(a)==red(a0) and red(b)==red(b0)
                stats['dyadic period checks']+=1
            for d in primerange(5,24):
                if M%d==0:
                    continue
                norms=[]
                for f in fs:
                    R=normalized(d,Q,f)
                    D=int(f.resultant(R))
                    assert gcd(D,Q)==1
                    norms.append(D)
                    stats['trace factors']+=1
                    if abs(D)%4!=3 or gcd(D,M*A*(A-4*Q)*d)>1:
                        continue
                    stats['usable factors']+=1
                    for j in range(1,d,2):
                        W=normalized(j,Q,f)
                        V=normalized(2*d-j,Q,f)
                        # R divides V+Q^(d-j) W in Z[X]/(f).
                        Z=(V+W*Q**(d-j)).rem(f)
                        T=(Z.to_field()*invert(R.to_field(),f.to_field())).rem(f.to_field())
                        assert all(c.q==1 for c in T.all_coeffs())
                        stats['opposite-lift equalities']+=1
                assert prod(norms)==homogeneous(M,d,A,Q),(M,d,A,Q,norms)
                stats['full norm products']+=1
    for label,count in sorted(stats.items()):
        print(label,count)
