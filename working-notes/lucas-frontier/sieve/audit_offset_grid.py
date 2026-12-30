"""Finite tests for offset-grid.md. Ian Doxsee's research with extensive
use of Astra 6.3. Run with Python 3. No external packages required.
"""
from math import gcd, prod
from itertools import product


def check_offsets():
    tests = 0
    for factors in [(3,), (5,), (7,), (9,), (27,), (3, 5), (5, 7), (9, 5)]:
        B = prod(factors)
        # Test arbitrary small local sets, including non-subgroups.
        prime = [next(p for p in range(2, a+1) if a % p == 0)
                 for a in factors]
        options = [[{0}, set(range(p-1)), {1, a-1}, {0, a//p}]
                   for p, a in zip(prime, factors)]
        for sets in product(*options):
            C = [i for i in range(B) if all(i % a in s for a, s in
                                             zip(factors, sets))]
            # A constant word off endpoints has no odd jump multiplicity.
            for beta in (0, B, 2*B):
                for gamma in range(3*B+1):
                    jumps = set()
                    for c, pos in product(C, [beta, -beta, gamma, -gamma]):
                        jumps.symmetric_difference_update({(pos-6*c) % (6*B)})
                    expected = gamma == beta or (gamma == 3*B and beta == 0)
                    assert (not jumps) == expected, (B, C, gamma, beta)
                    tests += 1
    print("Translated jump multisets checked", tests)


def check_orbits(h, l):
    # For D=11^h 19^l, s=4 and b=(5,1), so the multipliers
    # have orders 10 and 2 in the two components.
    m, r = 11**h, 19**l
    D = m*r
    j = 45*11**(h-1)*19**(l-1)
    for modulus in (11**(h-1), 9*19**(l-1)):
        assert (pow(2, j, modulus)+1) % modulus == 0
    A = [a for a in range(D) if pow(a, 10, m) == 1 and pow(a, 2, r) == 1]
    assert len(A) == 20
    # Pick an actual inertia class even if the arithmetic would exclude E=1.
    width = 1
    while (width+1)**10 <= r:
        width += 1
    v = next(v for v in range(1, D, m) if gcd(v, r) == 1 and
             all((v*i-z) % r for i in range(1, width+1)
                 for z in range(-width, width+1)))
    inv = pow(v, -1, D)
    units = [i for i in range(1, D//2+1) if gcd(i, D) == 1]
    orbit = {}
    count = 0
    for x in units:
        if x not in orbit:
            for a in A:
                orbit[a*x % D] = count
            count += 1
    assert count*10 == len(units)
    # The coordinate for xA is sum on xA modulo global sign. Enlarging
    # to xA union xvA flips also the coordinate corresponding to x/v.
    all_bits = (1 << count)-1
    failures = [0, 0]
    tested = 0
    for d in (0, 6, 3):
        prefix = sum(d*i < D for i in units) if d else 0
        a = b = 0
        for x in units[:prefix]:
            a ^= 1 << orbit[x]
            b ^= (1 << orbit[x]) ^ (1 << orbit[inv*x % D])
        for pos in range(len(units)+1):
            if 0 < abs(pos-prefix) < len(units):
                failures[0] += a in (0, all_bits)
                failures[1] += b in (0, all_bits)
                tested += 1
            if pos < len(units):
                x = units[pos]
                a ^= 1 << orbit[x]
                b ^= (1 << orbit[x]) ^ (1 << orbit[inv*x % D])
    print(D, count, v, tested, *failures)


if __name__ == "__main__":
    check_offsets()
    print("D orbits v nonconstant_words constant_A constant_union")
    for h, l in [(1, 1), (2, 1), (1, 2), (3, 1), (2, 2), (1, 3)]:
        check_orbits(h, l)
