"""Exact binary-polynomial and cyclic difference tests. Requires SymPy."""
from collections import Counter
from sympy import primerange, primitive_root


def divide(a, b):
    quotient = 0
    while a.bit_length() >= b.bit_length():
        shift = a.bit_length() - b.bit_length()
        quotient ^= 1 << shift
        a ^= b << shift
    return quotient, a


def solve(a, b, t):
    # Maintain a = u*S, b = v*S modulo the initial b.
    u, v = 1, 0
    while b:
        while a.bit_length() >= b.bit_length():
            shift = a.bit_length() - b.bit_length()
            a ^= b << shift
            u ^= v << shift
        a, b, u, v = b, a, v, u
    multiplier, remainder = divide(t, a)
    if remainder:
        return None, a
    x = 0
    while multiplier:
        j = multiplier.bit_length() - 1
        x ^= u << j
        multiplier ^= 1 << j
    return x, a


def masks(q):
    h = (q - 1) // 2
    g = int(primitive_root(q))
    if g % 2 == 0:
        g += q
    powers = []
    w, signs, target = 1, 0, 0
    for i in range(h):
        powers.append(w)
        signs |= (g * w // q % 2) << i
        w = w * g % q
    assert w == q - 1
    ref = [int(pow(x, -1, q) * 2 > q) for x in powers] + [1]
    for i in range(h):
        target |= (ref[i] ^ ref[i + 1]) << i
    modulus = (1 << h) + 1
    x, common = solve(signs, modulus, target)
    if x is None:
        return 'inconsistent', []
    delta = common.bit_length() - 1
    if delta > 10:
        raise ValueError(('too many solutions', q, delta))
    x = divide(x, modulus)[1]
    kernel = divide(modulus, common)[0]
    ans = []
    for i in range(1 << delta):
        if i:  # Gray code enumeration
            x ^= kernel << ((i & -i).bit_length() - 1)
        ans.append(sum((1 << powers[-j]) + (1 << (q - powers[-j]))
                       for j in range(h) if (x >> j) & 1))
    return ('deficient' if delta else 'unique'), ans


def diff(x, s, q):
    return x ^ (((x << s) & ((1 << q) - 1)) | (x >> (q - s)))


def minimum(q, solutions, triple=False):
    best = q + 1
    for y in solutions:
        for origin in (0, 1):
            d = diff(y ^ origin, 1, q)
            for s in range(1, q // 2 + 1):
                ds = diff(d, s, q)
                if not triple:
                    best = min(best, ds.bit_count())
                    continue
                for t in range(1, s + 1):
                    best = min(best, diff(diff(ds, t, q), s * t % q, q).bit_count())
    return best


if __name__ == '__main__':
    counts = Counter()
    impossible, pairs, triples = [], [], []
    for q in primerange(73, 10001):
        status, solutions = masks(q)
        counts[status] += 1
        if not solutions:
            impossible.append(q)
            continue
        weight = minimum(q, solutions)
        assert weight > 8
        pairs.append((weight, q))
        if 211 <= q <= 499 or q in (199, 997, 3001):
            weight = minimum(q, solutions, True)
            if q == 199:
                print('control', q, weight)
                assert weight <= 64
                continue
            assert weight > 64
            triples.append((weight, q))
    print(counts)
    print('inconsistent at', *impossible)
    print('two differences, least weight and prime', min(pairs))
    print('four differences, least weight and prime', min(triples))
    print('four differences, last two', triples[-2:])
