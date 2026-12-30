"""Certificate verifier for the simultaneous annihilator. Python 3.9+ and SymPy."""
from math import gcd
from sympy import Matrix, isprime, n_order, primerange, primitive_root

if not __debug__:
    raise RuntimeError("Assertions must stay enabled")

# Conductor, claimed period, split rational prime.
CASES = [
    (163, 3, 977), (277, 6, 1109), (349, 6, 2791), (397, 6, 2381),
    (547, 3, 5471), (607, 3, 3643), (709, 6, 4253), (853, 3, 3413),
    (937, 3, 5623), (1009, 3, 2017), (1399, 3, 2797), (1699, 3, 10193),
    (1777, 6, 7109), (1789, 6, 17891), (1879, 3, 7517), (1951, 3, 15607),
    (2131, 3, 4261), (2311, 3, 4621), (2689, 3, 26891),
    (2797, 6, 39157), (2803, 3, 28031),
]


def rem(x, y):
    """Polynomial remainder with coefficients packed as bits."""
    while x.bit_length() >= y.bit_length():
        x ^= y << (x.bit_length() - y.bit_length())
    return x


def gcd2(x, y):
    while y:
        x, y = y, rem(x, y)
    return x


def period(p):
    d = (p - 1) // 2
    a = next(i for i in range(3, p, 2) if n_order(i, p) == 2*d)

    def trace_index(i):
        return min(i % p, -i % p)

    # Trace basis eta_i, with eta_0 zero in characteristic two.
    # Guess coefficients using the inverse trace, then certify by multiplication.
    t = [0] * (d + 1)
    for i in range(1, d + 1, 2):
        for j in range(1, a):
            for k in (2*a*i + j, 2*a*i - j):
                if k % p:
                    t[trace_index(k)] ^= 1
    for i in range(1, d + 1):
        assert t[trace_index(i - a)] ^ t[trace_index(i + a)] == (
            int(i < a) ^ int(p - i < a)
        )

    signs = digits = 0
    i = 1
    for j in range(d):
        r = trace_index(i)
        signs |= ((a*r // p) % 2) << ((-j) % d)
        digits |= t[r] << j
        i = i*a % p
    divisor = gcd2((1 << d) | 1, gcd2(signs, digits))
    assert divisor != 3  # the sign row has odd weight
    if divisor == 1:
        return 1
    return next(j for j in range(1, d + 1) if rem((1 << j) | 1, divisor) == 0)


def split_test(p, ell, h):
    """Try every projective parameter separately for the three twists."""
    assert isprime(ell) and ell % p in (1, p - 1)
    for x in range(3, ell - 1):
        traces = [2, x]
        for _ in range(2, p + 1):
            traces.append((x*traces[-1] - traces[-2]) % ell)
        if traces[p] == 2:
            break
    assert traces[p] == 2 and len(set(traces)) == (p + 1) // 2
    residues = {pow(i, h, p) for i in range(1, p)}
    indices = sorted({min(y, p-y) for y in residues})
    assert len(indices) == (p - 1) // (2*h)
    squares = {i*i % ell for i in range(1, ell)}
    for c in (-1, 0, 1):
        assert all((1 + c*traces[i]) % ell for i in indices)
        tests = [(traces[i], (1 + c*traces[i]) % ell in squares) for i in indices]

        def constant(z):
            first = None
            for y, denominator in tests:
                numerator = 1 if z == ell else (z - y) % ell
                if not numerator:
                    continue
                bit = (numerator in squares) ^ denominator
                if first is not None and first != bit:
                    return False
                first = bit
            return True

        good = [z for z in range(ell + 1) if constant(z)]
        assert good == ([(-c) % ell] if c else [2, ell - 2, ell]), (p, c, good)


def cubic(p):
    """Products of periods and residue triples in the cyclic cubic subfield."""
    a = primitive_root(p)
    assert p % 3 == 1
    cosets = [{pow(a, 3*i + k, p) for i in range((p - 1)//3)} for k in range(3)]
    table = []
    for C in cosets:
        def count(t):
            return sum((t - i) % p in C for i in cosets[0])

        table.append(tuple(count(next(iter(T))) - count(0) for T in cosets))
    # Row j of M gives the product theta_0 theta_j.
    M = Matrix(table)
    N = M.extract([2, 0, 1], [2, 0, 1])  # multiplication by theta_1
    _, A, B, C = map(int, M.charpoly().all_coeffs())

    def primes_above(r):
        roots = [t for t in range(r) if (((t+A)*t+B)*t+C) % r == 0]
        valid = []
        for t in roots:
            for u in roots:
                v = (-1-t-u) % r
                triple = (t, u, v)
                # Check all products with theta_0. The final check on the set
                # of triples verifies all products by cyclic rotation.
                if all((x*t+y*u+z*v-t*w) % r == 0
                       for (x, y, z), w in zip(table, triple)):
                    valid.append(triple)
        # Repeated roots of the period polynomial need a second generator.
        valid = [(t,u,v) for t,u,v in valid
                 if (table[0][0]*u + table[0][1]*v + table[0][2]*t - u*u) % r == 0]
        assert len(valid) == 3
        t, u, v = valid[0]
        ordered = [(t,u,v), (u,v,t), (v,t,u)]
        assert set(valid) == set(ordered)
        return ordered

    def norm(a, b):
        # Norm of q + a theta_0 + b theta_1.
        _, x, y, z = map(int, (-a*M - b*N).charpoly().all_coeffs())
        return lambda q: ((q+x)*q+y)*q+z

    return primes_above, norm


def generation(p, ell, bound=10):
    primes_above, norm = cubic(p)
    plist = [r for r in primerange(2, 2*p//9 + 1) if pow(r, (p-1)//3, p) == 1]
    plist.append(ell)
    basis = {}

    def add(mask):
        while mask:
            j = mask.bit_length()
            if j not in basis:
                basis[j] = mask
                break
            mask ^= basis[j]

    targets = []
    for j, r in enumerate(plist):
        roots = primes_above(r)
        add(7 << (3*j))  # the rational prime ideal
        targets.extend((r, 1 << (3*j+i), t, u) for i, (t,u,v) in enumerate(roots))
        if r == ell:
            add(1 << (3*j))
            add(2 << (3*j))
    hi = sum(4 << (3*j) for j in range(len(plist)))
    lo = (hi >> 1) | (hi >> 2)
    for a in range(bound+1):
        for b in range(-bound, bound+1):
            if gcd(a,b) != 1:
                continue
            value = norm(a,b)
            for q in range(-15*bound, 15*bound+1):
                left = abs(value(q))
                if not left:
                    continue
                mask = 0
                for r, bit, t, u in targets:
                    if left % r == 0 and (a*t+b*u+q) % r == 0:
                        left //= r
                        mask |= bit
                        if left == 1:
                            for _ in range(3):
                                add(mask)
                                mask = ((mask & lo) << 1) | ((mask & hi) >> 2)
                            break
            if len(basis) == len(targets):
                return len(targets)
    raise AssertionError((p, len(basis), len(targets)))


if __name__ == "__main__":
    covered = {p for p, h, ell in CASES}
    periods = {p: period(p) for p in primerange(17, 3000)}
    assert len(periods) == 424
    assert [(p,h) for p,h in periods.items() if h != 1 and p not in covered] == [
        (491,7), (827,7), (941,10), (2161,5), (2927,7)]
    # Example of the symbolic inequality. The three indices are distinct
    # modulo cubes, so 1+X+X^2, the nontrivial cubic factor, kills the class.
    p, ell = 2311, 4621
    assert periods[p] == 3 and len({pow(i, (p-1)//3, p) for i in (1,2,3)}) == 3
    assert (ell - 3 - 2*2*7)**2 > (4*2*6)**2 * ell
    for p, h, ell in CASES:
        assert isprime(p) and h in (3, 6) and periods[p] == h
        split_test(p, ell, h)
        print(p, h, ell, generation(p, ell))
    print("Verified", len(CASES), "conductors.")
