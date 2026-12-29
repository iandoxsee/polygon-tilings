"""Small tests of the selection process, including several short coordinates at once."""
from math import gcd,lcm
from fractions import Fraction
from collections import Counter
import random

def norm(x):
    x=x%1
    return min(x,1-x)

def trial(m,W,B,U,R,out):
    L=1
    short=[]
    left=list(U)
    while True:
        changed=False
        for u in left:
            for rr in range(L,B*L+1,L):
                s=(u*rr)%m
                if s>B*L:continue
                c=(rr*u-s)//m
                d=gcd(rr,s,c)
                r,s,c=rr//d,s//d,c//d
                assert 1<=s<=r and W%r==0 and gcd(c,r)==1
                M=lcm(L,r)
                assert M<=B*L and W%M==0
                L=M
                short.append((u,r,s,c))
                left.remove(u)
                changed=True
                break
            if changed:break
        if not changed:break
    D=gcd(L,m)
    n=m//D
    E=pow(D*L,-1,n)
    c1=Fraction(pow(n,-1,D),D)
    x=Fraction(1,R)
    Q=lcm(R,D)
    t=next(a for a in range(D) if gcd(a,D)==1
           and (x-a*c1).denominator==Q and (2*x-a*c1).denominator!=D)
    z=next(z for b in range(L) if (z:=(x-t*c1+b)/L).denominator==L*Q)
    lam=(D*L*E-1)//n
    j0=(int(D*(L*z-x))*pow(lam,-1,D*L))%(D*L)
    for u,r,s,c in short:
        phase=(t*u*c1+(L*s//r)*z)%1
        assert norm(phase)!=x
        for j in [j0,j0+L,j0+2*L]:
            assert (s*x/r+Fraction(c*j,r))%1==phase
        out['short_relations']+=1
    for u in left:
        for rr in range(L,B*L+1,L):
            assert min(u*rr%m,-u*rr%m)>B*L
        out['remaining_relations']+=1
    out['instances']+=1
    out['multiple_short']+=len(short)>1
    out['nontrivial_offsets']+=D>1

if __name__=='__main__':
    out=Counter()
    rng=random.Random(913)
    for m in (5*1009,7*1009,3*5*1009,3*7*1013,5*7*1013,3*10007):
        for W in (6,10,12,15,21,24,28,30):
            U=[u for u in range(2,m-1) if gcd(u,m)==1 and 0<u*W%m<=W]
            for B in (2,3,5):
                if 2*B*W**2>=m:continue
                for R in range(3,12):
                    rng.shuffle(U)
                    trial(m,W,B,U,R,out)
    for k in sorted(out):print(k,out[k])
