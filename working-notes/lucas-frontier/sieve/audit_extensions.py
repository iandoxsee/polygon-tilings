"""Small exact tests of monomial rank and primitive-jump congruences."""
from random import Random
from math import gcd,lcm,prod
from itertools import product


def rank(vectors):
    basis={}
    for u in vectors:
        while u:
            i=u.bit_length()
            if i not in basis:
                basis[i]=u
                break
            u^=basis[i]
    return len(basis)


def check_ranks():
    count=large=0
    rng=Random(1129)
    for caps in ((2,),(4,),(8,),(4,2),(4,4),(2,2,2),(8,4),(4,4,2),(8,8)):
        E=list(product(*(range(m) for m in caps)))
        index={e:i for i,e in enumerate(E)}
        L=len(E)
        for bits in (range(1,1<<L) if L<=8 else (rng.randrange(1,1<<L) for _ in range(150))):
            J=[e for i,e in enumerate(E) if bits>>i&1]
            def translate(a):
                out=0
                for e in J:
                    new=tuple(i+j for i,j in zip(a,e))
                    if new in index:
                        out|=1<<index[new]
                return out
            dim=rank(translate(a) for a in E)
            def weight(e):
                return sum(i*L//m for i,m in zip(e,caps))
            leading=min(J,key=lambda e:(weight(e),e))
            assert dim>=prod(m-i for m,i in zip(caps,leading))
            if 2*weight(leading)<L:
                assert 2*dim>L
                large+=1
            count+=1
    print("ideal ranks checked",count)
    print("low-weight leading terms",large)


def check_progressions():
    count=common=0
    for m in range(35,200,2):
        if any(m%(i*i)==0 for i in range(2,int(m**.5)+1)):continue
        for u in range(2,m-1):
            if gcd(u,m)>1:continue
            short=[(r,s) for r in range(2,11) for s in range(1,r+1) if (u*r-s)%m==0]
            if not short:continue
            L,s=min(short)
            D=gcd(L,m)
            n=m//D
            E=pow(D*L,-1,n)
            lam=(D*L*E-1)//n
            c=pow(n,-1,D)
            assert gcd(lam,D*L)==1
            for R in range(3,12):
                M=lcm(D,R)
                t=next(t for t in range(D) if gcd(t,D)==1
                       and gcd(M//R-t*c*(M//D),M)==1
                       and M//gcd(2*M//R-t*c*(M//D),M)!=D)
                a=next(i for k in range(L) if gcd((i:=M//R-t*c*(M//D)+k*M),L*M)==1)
                assert ((u*t*c*(M//D))*L+s*a-L*M//R)%(L*M)
                assert ((u*t*c*(M//D))*L+s*a+L*M//R)%(L*M)
                b=(D*a-D*M//R)
                assert b%M==0
                j0=(b//M)*pow(lam,-1,D*L)%(D*L)
                for j in (j0,j0+D*L):
                    assert j%D==t
                    assert (D*L*M*j*E - D*a*n - M*j + D*M*n//R)%(D*L*M*n)==0
                    assert (j*u-j*E*s*D-u*t*c*n)%m==0
                count+=1
                common+=(D>1)
    print("primitive progressions",count)
    print("nontrivial offsets",common)


if __name__=='__main__':
    check_ranks()
    check_progressions()
