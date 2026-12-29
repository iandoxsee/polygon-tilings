"""Independent integer checks of the reduced-residue gap lemma, Python 3.10+."""
from math import gcd, prod
from fractions import Fraction
from sympy import factorint


def check(m):
    primes=list(factorint(m))
    a=[j for j in range(m) if gcd(j,m)==1]
    n=len(a)
    # Check the close-pair count for the first few shifts, before
    # any divisor majorization. The final shift may wrap around.
    u=set(a)
    cumulative=0
    for j in range(1,12):
        actual=sum((x+j)%m in u for x in a)
        model=prod(p-1 if j%p==0 else p-2 for p in primes)*(m//prod(primes))
        assert actual==model
        cumulative+=actual
        assert cumulative*m<=3*j*n*n
    short=0
    for j in range(1,1+m//(32*n)):
        short+=sum((x+j)%m in u for x in a)
    assert short*8<=n
    subsets=[a]
    # Test arbitrary omissions, including discarding every other point.
    if n>=2:
        subsets.extend((a[::2],a[1::2],a[:n//2],a[n//2:]))
    fraction=Fraction(1)
    for subset in subsets:
        L=sorted(y-x for x,y in zip(subset,subset[1:]+[subset[0]+m]))
        # Two copies of the cyclic gaps occur on the sign circle.
        twice=sorted(L*2)
        fraction=min(fraction,Fraction(sum(twice[:len(L)]),2*m))
    assert fraction>=Fraction(1,256)
    return fraction,len(subsets)


if __name__=='__main__':
    assert __debug__
    winner=(Fraction(1),0)
    total=0
    ms=[*range(1,1201),2310,30030,510510]
    for m in ms:
        f,k=check(m)
        winner=min(winner,(f,m))
        total+=k
    print('Moduli, shifts, subsets:',len(ms),len(ms)*11,total)
    print('Least tested half-gap mass and modulus:',*winner)
