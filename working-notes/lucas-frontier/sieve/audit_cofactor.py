"""Binary checks of the cofactor transform, Python 3 and SymPy.

Use independent weights on each residue modulo t. This checks all characters
including nontrivial ones, without selecting a finite extension of F_2.
The parameter w=2 below also tests the algebra at small primes with
artificial w. These computations do not verify class group implications.
"""
from itertools import product
from math import gcd
from sympy import primitive_root, totient, n_order


def rotate(bits, shift, n):
    shift %= n
    return ((bits << shift) & ((1 << n)-1)) ^ (bits >> (n-shift))


def lifts(p, a, t):
    q = p**a
    eta = pow(int(primitive_root(q)), q//p, q)
    for i in range((p-1)//2):
        u = pow(eta, i, q)
        while gcd(u, t) != 1:
            u += q
        yield u


def transform(p, a, t, w):
    assert gcd(t, p) == 1 and a >= 2*w >= 2
    q, d = p**a, p**w
    M, L = q//d, q//(d*d)
    n, slope = t*q, 1+2*t*M
    inner_count = outer_count = 0
    for u in lifts(p, a, t):
        v = pow(u, -1, M)
        outer = [0]*t
        # Direct double transform at X = W^(tL), using W^M=1.
        for s in range(M):
            for ell in range(t):
                x = u*(1+d*s) + q*ell
                bits = 0
                for k in range(d):
                    y = x*(1+k*t*M)
                    bit = (slope*y//n + y//n) % 2
                    if bit:
                        bits ^= 1 << k
                        outer[x % t] ^= 1 << ((s+t*L*k) % M)
                # Multiply through by 1+X^(1/u).
                start = (-v*(x//(t*M))) % d
                target = (1 << start) ^ (1 << ((start-2) % d))
                assert bits ^ rotate(bits, v, d) == target
                inner_count += 1
        # Multiply the double transform by 1+W^(t/u). The factor
        # 1+X^(-2) was not canceled in the direct computation.
        b, r = divmod(u, d)
        for i in range(t):
            raw = outer[(r+d*i) % t]
            start = ((i-b)*v) % M
            target = (1 << start) ^ (1 << ((start-2*t*L) % M))
            assert raw ^ rotate(raw, t*v, M) == target
            outer_count += 1
    return inner_count, outer_count


def formal(p, t, w=1):
    # A stronger check of the reduction of the formal polynomial with d=p^w.
    # Allow independent coefficients on every (u,i), even for nonunits.
    d, h, f = p**w, (p-1)//2, int(totient(p-1))
    a = 2*w
    while p**(2*(a-w))*f**f <= (d*t*h)**(2*f):
        a += 1
    M = p**(a-w)
    ulist = list(lifts(p, a, t))
    pivots = {}
    for u in ulist:
        others = [pow(v, -1, M) for v in ulist if v != u]
        part = set()
        for flags in product(range(2), repeat=h-1):
            shift = d*t*sum(b*v for b, v in zip(flags, others)) % M
            part ^= {shift}
        for i in range(t):
            pos = (u % d+d*i)*pow(u, -1, M)
            col = {(x+pos) % M for x in part}
            while col:
                j = max(col)
                if j not in pivots:
                    pivots[j] = col
                    break
                col ^= pivots[j]
            assert col
    assert len(pivots) == h*t
    return a, len(pivots)


if __name__ == '__main__':
    assert __debug__
    print('w, a, triples (p,a,t), direct inner transforms, residue columns')
    for w, a, primes in [(1, 2, (3,5,7,11,13,17,19)),
                          (1, 3, (3,5,7,11)), (1, 4, (3,5,7)),
                          (2, 4, (3,5,7))]:
        counts = [transform(p,a,t,w) for p in primes
                  for t in range(1,p,2)]
        print(w, a, len(counts), sum(x for x,y in counts),
              sum(y for x,y in counts))
    print('p, t, first layer meeting bound at w=1, independent columns')
    for p, t in [(3,1),(5,3),(7,5),(11,9),(13,7),(17,15),(19,17),(23,21)]:
        print(p,t,*formal(p,t))

    print('Additional examples: p,t,w,a,inner,outer,first layer,independent columns')
    for p,t in [(3,2),(3,7),(3,8),(3,19),(3,35),(5,12),(5,23),(5,27),(7,16),(7,29),(11,15)]:
        odd = int(totient(t))
        odd //= odd & -odd
        e = int(n_order(2,odd)) if odd>1 else 1
        w = 1
        while e % p == 0:
            e //= p
            w += 1
        a = 2*w + 1
        print(p,t,w,a,*transform(p,a,t,w),*formal(p,t,w))
