"""Direct binary checks of both transforms in the explicit cutoff draft."""
from math import gcd
from sympy import primitive_root, totient
from itertools import product


def rotate(a, s, n):
    s %= n
    return ((a << s) & ((1 << n)-1)) ^ (a >> (n-s))


def surfaces(q, w, j):
    d = q**w
    m = q**j
    M = m//d
    L = M//d
    assert j >= 2*w
    eta = pow(int(primitive_root(m)), m//q, m)
    r = 1+2*M
    count = 0
    for u in (pow(eta,i,m) for i in range((q-1)//2)):
        assert pow(u,q-1,m)==1
        v = pow(u,-1,M)
        outer = 0
        for s in range(M):
            y = 1+d*s
            x = u*y
            inner = 0
            for t in range(d):
                a = x*(1+t*M)
                bit = (r*a//m+a//m)%2
                inner ^= bit << t
                outer ^= bit << ((s+L*t)%M)
            # (1+X^(1/u)) times the original sum over t.
            start = (-v*(x//M))%d
            target = (1<<start) ^ (1<<((start-2)%d))
            assert inner ^ rotate(inner,v,d) == target
            count += 1
        # (1+W^(1/u)) times the twofold transform of the signs.
        start = (-v*(u//d))%M
        target = (1<<start) ^ (1<<((start-2*L)%M))
        assert outer ^ rotate(outer,v,M) == target
    return count


def formal(q):
    d = q
    h = (q-1)//2
    f = int(totient(q-1))
    j = 2
    while q**(2*(j-1))*f**f <= (d*h)**(2*f):
        j += 1
    M = q**(j-1)
    eta = pow(int(primitive_root(M)), M//q, M)
    U = [pow(eta,i,M) for i in range(h)]
    terms = []
    for u in U:
        others = [pow(v,-1,M) for v in U if v!=u]
        part = set()
        for bits in product(range(2), repeat=h-1):
            part ^= {(u%d * pow(u,-1,M)+d*sum(s*b for s,b in zip(bits,others)))%M}
        terms.append(part)
    # At least one monomial from the u=1 product remains isolated.
    unique = terms[0].difference(*terms[1:])
    assert unique
    return j, len(unique)


if __name__=='__main__':
    for w, j, primes in [(1,2,[3,5,7,11,13,17,19,23,29,31]),
                          (1,3,[3,5,7,11,13]),(1,4,[3,5,7]),(2,4,[3,5,7])]:
        print('w, j, direct inner transforms, outer transforms',
              w, j, sum(surfaces(q,w,j) for q in primes),sum(q//2 for q in primes))
    for q in [3,5,7,11,13,17,19,23,29]:
        print('prime, first layer meeting bound, isolated residues',q,*formal(q))
