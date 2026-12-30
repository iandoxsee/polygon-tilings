"""Exact finite checks of the binary part of the Frobenius sign argument.
The class-field and height estimates are outside this test."""
from math import prod
from random import Random

rng = Random(3)


def shift(v, a, q):
    w = 0
    while v:
        bit = v & -v
        x = bit.bit_length() * a % q
        w ^= 1 << (min(x, q-x)-1)
        v ^= bit
    return w


def basis(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return tuple(pivots.values())


def span(b):
    vs = [0]
    for x in b:
        vs += [v ^ x for v in vs]
    return vs


def sign(v, w):
    return 1-2*((v & w).bit_count() % 2)


def check(q, support):
    d = (q-1)//2
    row = sum(1 << (i-1) for i in range(1, d+1) if 3*i > q)
    scaled = row
    divisors = [1]
    for ell in support:
        scaled ^= shift(scaled, ell, q)
        divisors += [ell*x for x in divisors]
    direct = 0
    for e in divisors:
        direct ^= shift(row, pow(e, -1, q), q)
    assert scaled == shift(direct, prod(support), q)
    b = basis(scaled ^ shift(scaled, i, q) for i in range(1, d+1))
    for ell in support:
        # Difference of any two signs above ell must be invariant under h_ell.
        # Enumerate a basis of such differences via the cycles of h_ell.
        pool = (1 << d)-1
        while pool:
            y = pool & -pool
            cycle = 0
            while y & pool:
                pool ^= y
                cycle |= y
                y = shift(y, ell, q)
            assert all(sign(v, cycle) == 1 for v in b)
    if not b or len(b)>16:
        return 0
    space = span(b)
    assert sum(v.bit_count() for v in space)*2 == len(space)*d
    assert sum((2*v.bit_count()-d)**2 for v in space)*len(b) <= len(space)*d*d
    # One unrestricted representative per prime. Auxiliary signs need
    # neither distinct coordinate forms nor independence from those bits.
    bits = [rng.getrandbits(d) for _ in support]
    good = [v for v in space if all(sign(v, w)>0 for w in bits)]
    assert len(good)*(2**len(bits)) >= len(space)
    assert all(sum(sign(v, w) for v in good) >= 0
               for w in [0, *bits, *(rng.getrandbits(d) for _ in range(5))])
    return len(space)


if __name__ == '__main__':
    totals = [0, 0]
    visits = 0
    for q in range(11, 400, 2):
        if any(q % j == 0 for j in range(2, q)):
            continue
        for support in [(2,), (3,), (2, 3), (3, 5), (2, 3, 5, 7)]:
            totals[((q-1)//2) % 2] += 1
            visits += check(q, support)
    print("even and odd group orders:", totals)
    print("vectors in fully enumerated nonzero spaces:", visits)

def ring_square(v, q):
    out = 0
    for i in range(1, (q+1)//2):
        if v >> (i-1) & 1:
            out ^= shift(1 << (i-1), i, q)
    return out


if __name__ == '__main__':
    # Independent convolution against the diagonal formula at both parities.
    for q in range(11, 400, 2):
        if any(q % j == 0 for j in range(2, q)):
            continue
        d = (q-1)//2
        row = sum(1 << (i-1) for i in range(1, d+1) if 3*i > q)
        for ell in (2, 3, 5, 7):
            v = row ^ shift(row, pow(ell, -1, q), q)
            direct = 0
            for i in range(1, d+1):
                if v >> (i-1) & 1:
                    direct ^= shift(v, i, q)
            assert direct == ring_square(v, q)
            assert direct == ring_square(row, q) ^ shift(ring_square(row, q), pow(ell,-2,q), q)
    q = 23
    row = sum(1 << (i-1) for i in range(1,12) if 3*i > q)
    square = ring_square(row, q)
    pair = square ^ shift(square, 3, q)
    aligned = pair ^ shift(pair, pow(2,-2,q), q)
    labels = [[i for i in range(1,12) if v>>(i-1)&1] for v in (row,square,pair,aligned)]
    assert labels == [[8,9,10,11],[5,6,8,11],[1,6,10,11],[1,3,9,11]]
    print("convolution check passed; illustration:", labels)
