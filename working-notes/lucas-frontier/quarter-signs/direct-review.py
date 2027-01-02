"""Audit the order-three construction by direct recurrence and divisor inversion."""
from math import gcd, isqrt, prod
if not __debug__: raise SystemExit('Run with assertions')

def primes(n):
    return [p for p in range(2,n+1) if all(p%q for q in range(2,isqrt(p)+1))]

def check(L,B):
    tests=primes(B)
    M=8*prod(tests)**2
    P=M**(3*L)+1
    Q=P*P-M
    assert gcd(P,Q)==1 and 0<Q<P*P<2*Q
    u=[0,1]
    layers=[0,1]
    corrected=[]
    for n in range(2,L+1):
        u.append(P*u[-1]-Q*u[-2])
        a,r=divmod(u[n],prod(layers[i] for i in range(2,n) if n%i==0))
        assert a and not r
        layers.append(a)
        if n<=30: continue
        factors=[q for q in tests if n%3==0 and (n//3)%q==0]
        b=factors[0] if len(factors)==1 else 1
        if b>1: corrected.append((n,b))
        d=sum(gcd(i,n)==1 for i in range(n))//2
        k=d//2
        assert P**(2*k+2-d)>2**(5*d+5)*(9*b*n*n)**d*(M//b)**(k+1)
        assert abs(a)%b==0
        R=abs(a)//b
        assert R%8==1 and all(R%p==1 for p in tests)
        assert gcd(R,n)==1
        assert isqrt(R)**2!=R
        if all((n//p)%p for p in tests if n%p==0):
            for q in tests:
                if q>=5 and n%q==0:
                    Y=prod(u[q*j]//u[j] for j in range(1,n//q+1) if (n//q)%j==0)
                    sq,r=divmod(abs(b*Y),R)
                    assert not r and isqrt(sq)**2==sq and b*Y%3!=0
                    assert (b*Y if b*Y%3==1 else -b*Y)>0
    print('L,B',L,B,'index count',L-30,'bit lengths P,Q',P.bit_length(),Q.bit_length())
    print('corrections',corrected)

check(42,67)
check(51,53)
