"""Finite checks of one-step.md. Python 3.10+, standard library, assertions on."""
from fractions import Fraction as F
from math import gcd


def parity(items):
    out=set()
    for x in items:
        out.symmetric_difference_update((x,))
    return out


def changes(J,e,U,q,corrections):
    # Unreduced jumps in rational coordinates. Each deleted point
    # and each optional correction contributes both ends.
    for i in range(1,J+1):
        s=(i-1)%e
        for j in range(i):
            yield F(U-e*j,i)
            yield F(i*q-s-e*j,i)
        for k in range(i+1,J+1):
            if (k-1)%e==0:
                y=F(k*q,i)
                yield y
                yield y-e
    for y in corrections:
        yield F(y)
        yield F(y-e)


def residues(p,q,e,K):
    """Check all residues, including 0 and q as unrestricted corrections."""
    J=K//q
    assert 0<J<p and (K-1)%e==0
    xs=[x for x in range(1,K+1,e) if gcd(x,p*q)==1]
    # At R=0 use the unrestricted count, omitting the multiples of q
    # as elsewhere. No multiple of pq occurs.
    C=[0]*p
    for x in range(1,K+1,e):
        if x%q:
            for i in range(1,x//q+1):
                C[x*pow(i,-1,p)%p]^=1
    for R in range(1,p):
        if R!=q%p:
            j=-pow(R,-1,p)%p
            j+=p*(j%2)
            assert (j*q+1)%p
            assert C[R]==sum((j*q+1)*x//(p*q)-j*x//p for x in xs)%2
    fixes=[y for y in (0,q) if C[y%p]]
    for y in fixes:
        C[y%p]^=1
    direct={r for r in range(p) if C[r]!=C[(r+e)%p]}
    predicted=parity(x.numerator*pow(x.denominator,-1,p)%p
                     for x in changes(J,e,K,q,fixes))
    assert direct==predicted
    return p,p-2


def lifted(J,e,V,A):
    """Test the original rational intervals for either orientation of A."""
    assert (V-1)%e==(A-1)%e==0
    raw=[]
    for i in range(1,J+1):
        lo,hi=sorted((V,i*A))
        raw.extend(F(x,i) for x in range(lo+1,hi+1) if (x-1)%e==0)
        raw.extend(F(k*A,i) for k in range(i+1,J+1) if (k-1)%e==0)
    # Corrections can only toggle 0 and A.
    support=parity(raw)
    assert support-{0,A}
    assert support^{x-e for x in support}==parity(changes(J,e,V,A,()))
    if e==J==2:
        return
    B=abs(A)
    W=V if A>0 else -V-e
    k0=J-(J-1)%e
    M=max(W,k0*B)
    assert (M-e if W==k0*B else M)==max(x if A>0 else -x for x in support)


def circle(J,alpha):
    return frozenset(parity((alpha+j)/i
                            for i in range(1,J+1) for j in range(i)))


def rational_grids():
    params=sorted({F(a,d) for d in range(1,25) for a in range(d)})
    comparisons=0
    for J in range(2,11):
        lhs={alpha:circle(J,alpha) for alpha in params}
        for c in (F(0),F(1,2)):
            for beta in params:
                rhs=frozenset((x+beta)%1 for x in lhs[c])
                matches=[a for a in params if lhs[a]==rhs]
                assert matches==([c] if not beta else [])
                comparisons+=len(params)
    return comparisons


if __name__=='__main__':
    jumps=floors=0
    for p,q in ((5,7),(7,17),(11,19),(13,29),(17,23),(19,43)):
        for T in range(1,p*q//2):
            for e,K in ((1,T),(2,p*q-2*T-2)):
                if K>=q:
                    a,b=residues(p,q,e,K)
                    jumps+=a
                    floors+=b
    print('Residue jumps',jumps,'slope differences',floors)
    for sign in (-1,1):
        count=0
        for J in range(2,9):
            for e in (1,2):
                for A in range(2,10):
                    for V in range(-13,14):
                        if (V-1)%e==(A-1)%e==0:
                            lifted(J,e,V,sign*A)
                            count+=1
        print('Sign of A',sign,'lifted interval checks',count)
    print('Rational grid comparisons',rational_grids())
