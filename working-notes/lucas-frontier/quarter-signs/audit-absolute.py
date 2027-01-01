"""Recheck the split prime test and both integer gaps, without floating point."""
from math import isqrt,prod

def prime(q):
    return q>1 and not any(q%d==0 for d in range(2,isqrt(q)+1))

def run(p,b,limit,h):
    d=p//2
    k=d//2
    accepted=[j*p+u for j in range(2,limit//p+2,2) for u in [-1,1]
              if j*p+u<=limit and prime(j*p+u)]
    L=prod(accepted)
    B=1<<b
    evenP=[q for q in range(1-B,B+1,4) if q%p]
    split=[l for l in accepted if l%p==1]
    for i,l in enumerate(split,1):
        sq={j*j%l for j in range(l//2+1)}
        via_values=[q for q in evenP if q%l in sq]
        via_euler=[q for q in evenP if pow(q,l//2,l)!=l-1]
        assert via_values==via_euler
        evenP=via_values
        # Direct verification at every nonidentity root at the indicated prime.
        z=next(v for a in range(2,l) if (v:=pow(a,(l-1)//p,l))!=1)
        assert pow(z,p,l)==1
        for j in range(1,p):
            t=(pow(z,j,l)+pow(z,-j,l))%l
            assert t not in (2,l-2)
            assert ((-2-t)*pow(2-t,-1,l))%l in sq
        if all(q>0 and isqrt(q)**2==q for q in evenP):break
    assert evenP==[v*v for v in range(1,isqrt(B)+1,2) if v%p]
    assert d==2*k and h%2==1 and d%h==0
    # Existing and improved integer thresholds.
    M1=1<<((7*d+5+b*(k+1)+1)//2)
    U=isqrt(B)
    M2=max((1<<(4*d+5))*U,(1<<(2*d+3))*U**(k+1))
    M=max(M1,M2)
    assert M*M >= (1<<(7*d+5))*B**(k+1)
    assert L>B*M*(M*M+4*B)
    print(p,'bits',L.bit_length(),'split tests',i,'last',l,
          'survivors',len(evenP),'threshold bits',M.bit_length())

if __name__=='__main__':
    assert __debug__
    run(337,19,500000,3)
    run(1009,7,3000000,9)
    run(1021,7,3000000,3)
