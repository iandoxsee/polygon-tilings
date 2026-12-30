"""One finite row versus signs and dyadic digits, in the prime group ring.
Python 3 and SymPy. Ian Doxsee used Astra 6.3 extensively.
"""
from sympy import isprime, n_order, primitive_root

CASES = [
    (277, 5, 1109), (397, 5, 6353), (1777, 5, 7109),
    (1789, 19, 42937), (2797, 5, 44753)
]


def remainder(x,y):
    assert y
    while x.bit_length() >= y.bit_length():
        x ^= y << (x.bit_length() - y.bit_length())
    return x


def gcd(x,y):
    while y:
        x,y = y,remainder(x,y)
    return x


def remove_one(x):
    """Remove all X+1 factors before testing the period."""
    assert x
    while not remainder(x,3):
        quotient = 0
        for j in range(x.bit_length()-1,0,-1):
            if (x>>j)&1:
                quotient ^= 1<<(j-1)
                x ^= 3<<(j-1)
        assert x==0
        x = quotient
    return x


def period(d,v):
    return next(j for j in range(1,d+1) if not remainder((1<<j)^1,v))


def check(p,a,l):
    assert isprime(p) and isprime(l) and l%(4*p)==1
    assert a%2 and n_order(a,p)==p-1
    d=(p-1)//2
    z=pow(int(primitive_root(l)),(l-1)//p,l)
    assert z!=1 and pow(z,p,l)==1
    # L(E_a) = X^a/(1+X^a) + X/(1+X) at a primitive pth root in characteristic 2.
    # X^i/(1+X^i) is the sum of X^{ik} for k=2,4,...,p-1 modulo p.
    # Normalize by removing the constant coefficient using Phi_p.
    coeff=[0]*p
    for i in (1,a):
        for k in range(2,p,2):
            coeff[i*k%p]^=1
    assert all(coeff[i]==coeff[-i] for i in range(1,p))
    mod=(1<<d)^1
    finite=sign=digit=0
    for j in range(d):
        inv=pow(a,-j,p)
        sign |= ((a*inv//p)&1)<<j
        digit |= coeff[pow(a,j,p)]<<j
        y=pow(z,inv,l)
        u=pow(y,(1-a)//2,l)*(1-pow(y,a,l))*pow(1-y,-1,l)%l
        assert u
        finite |= int(pow(u,(l-1)//2,l)==l-1)<<j
    joint=remove_one(gcd(gcd(sign,digit),mod))
    new=remove_one(gcd(finite,mod))
    assert period(d,joint)==6
    assert period(d,new)==3 and new==0b111
    j2=next(j for j in range(d) if pow(a,j,p) in (2,p-2))
    assert (j2%3==0)==(p!=2797)
    print(p,a,l,z,period(d,joint),period(d,new),j2)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("p a l z old new j2")
    for row in CASES:
        check(*row)
