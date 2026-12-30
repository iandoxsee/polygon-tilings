"""Exact checks for rotation-determinant.md. Python 3.10+, SymPy, assertions enabled."""
from math import gcd
from sympy import divisors, factorint, primerange, primitive_root, totient
from audit_sparse_steps import divisor, period


def differences(M, q, w):
    # Increment the prefix by one signed pair, tracking F(x)+F(x/w).
    D = 0
    for k in range(1, M*q//2+1):
        if gcd(k, M) == 1:
            x, y = k % q, w*k % q
            D ^= (1 << x) ^ (1 << (-x % q)) ^ (1 << y) ^ (1 << (-y % q))
        yield k, D


def example():
    M, q, r = 105, 64667, 3
    assert q > max(200*r*M, 2*(11+1)*M)
    assert q**(r-1) > (3*M)**r and q < 12*M*M
    assert primitive_root(q) == 2
    G = divisor(q, q+2)
    assert G.bit_length()-1 == 8 and period(G, q//2) == 217
    assert (q-1)//217 == 298
    assert pow(2, 2220, q//2) == 1 and pow(2, 555, q//2) != q//2-1
    assert pow(2, 1110, q//2) != q//2-1
    bounds = []
    for b in divisors(M):
        u = 1 << len(factorint(M//b))
        bounds.append(2*u*4**u*int(totient(b)))
    assert min(bounds) == 384
    w = pow(2,217,q)
    last = M*q//2
    for k,D in differences(M, q, w):
        assert (D==0)==(k==last)
    print("Example, interior cutoffs:", last-1)


def windows():
    # Exhaust all translated pairs of windows for which the progression
    # starts in the first window. Stop at first exit or one turn.
    pairs = 0
    q = 67
    for B in (3,6,12):
        for y in range(q):
            for x in range(B):
                for step in range(1,q):
                    i, t = 0,x
                    while t < B or (t-y)%q < B:
                        i += 1
                        t = (t+step)%q
                    if i >= 3:
                        d = min(step,q-step,2*step%q,(-2*step)%q)
                        assert d < B and (i-1)//2*d < 3*B
                        pairs += 1
    print("Progressions of length at least three:", pairs)
    assert [46*(130+13*j)%239 for j in range(10)] == [5,125,6,126,7,127,8,128,9,129]


if __name__ == "__main__":
    windows()
    for M,q,w,k in [(57,181,162,515),(15,19,8,104),(15,17,9,28)]:
        assert 1<w<q-1 and k<M*q//2
        assert next(d for i,d in differences(M,q,w) if i==k)==0
    example()
