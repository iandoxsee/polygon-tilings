"""Independent check of the joint-sign examples in binary group rings.
Run with Python 3.9+. Ian Doxsee used Astra 6.3 extensively.
This checks only finite identities for the six stated examples.
"""
from math import prod, gcd


def check(primes, m):
    D = prod(primes)
    n = D*m
    cubic = [{pow(a, i, p): i % 3 for i in range(p-1)}
             for p, a in zip(primes, [3, 2, 2])]
    weights = [1, 2, 2] if D == 1729 else [1, 1]

    def key(a):
        jac = sum(pow(a, (p-1)//2, p) != 1 for p in primes) % 2 if D == 1729 else 0
        return sum(L[a % p]*w for p, L, w in zip(primes, cubic, weights)) % 3 + 3*jac

    def translate(z, y):
        return {(v+y) % 3 + (v//3 ^ y//3)*3 for v in z}

    # Read the digit by summing even powers in R(z) + R(z^3).
    # In the tensor basis, nonunit D-exponents only contribute at
    # imprimitive characters, so omit them before evaluation at chi.
    # Of a conjugate pair retain the exponent in the positive half
    # modulo D. Either choice gives the same character. At each p | m
    # read the basis coordinate indexed by 1. A power contributes if its
    # exponent is 1 or 0 mod p, since 1 equals the sum of all nontrivial
    # powers mod 2. The sum is in the D-field, hence this reads its
    # coefficient exactly. The D-index uses the root zeta_N^m.
    counted = set()
    for v in range(1, n, D):
        if gcd(v, n) != 1:
            continue
        for i in range(2, n, 2):
            for x in [i*v % n, 3*i*v % n]:
                if x % D > D//2 or gcd(x, D) != 1 or x*(x-1) % m:
                    continue
                counted ^= {key(x*pow(m, -1, D) % D)}
    row = set()
    for j in range(D//3+1, D//2+1):
        if gcd(D, j) == 1:
            row ^= {key(j)}
    expected = row if m % 3 == 0 else translate(row, key(3))
    for r in [5, 11]:
        if m % r == 0:
            expected ^= translate(expected, key(pow(r, -1, D)))
    assert expected == counted, (D, m, counted, expected)
    # Modulo X^2+X+1 a cubic component survives precisely if not
    # all three of its bits agree. Check both quadratic labels.
    assert any(0 < len(counted.intersection(range(j, j+3))) < 3 for j in [0, 3])
    print('N', n, 'retained group ring positions', sorted(counted))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for m in [1, 3, 5, 15]:
        check([7, 13], m)
    for m in [1, 11]:
        check([7, 13, 19], m)
