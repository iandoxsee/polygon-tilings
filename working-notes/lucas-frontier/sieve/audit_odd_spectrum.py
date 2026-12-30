"""Check odd-component examples and the sign orientation independently.
Run python3 audit_odd_spectrum.py with SymPy. Ian Doxsee used Astra 6.3 extensively."""
from math import gcd
from sympy import cyclotomic_poly, isprime, n_order, primerange, primitive_root, factorint


def rem(x, y):
    assert y
    while x.bit_length() >= y.bit_length():
        x ^= y << (x.bit_length() - y.bit_length())
    return x


def phi(n):
    coeffs = cyclotomic_poly(n, polys=True).all_coeffs()
    return sum((int(x) & 1) << j for j, x in enumerate(reversed(coeffs)))


def data(q):
    assert isprime(q) and q > 3
    a = int(primitive_root(q))
    if a % 2 == 0:
        a += q
    d = (q - 1) // 2
    h = gcd(d, next(j for j in range(1, 2*d) if pow(a, j, q) == 2))
    assert int(n_order(2, q)) // gcd(int(n_order(2, q)), 2) == d // h
    return a, d, h


def test(q, e):
    a, d, h = data(q)
    assert e > 1 and e % 2 == 1 and h % e == 0
    assert pow(3, (q - 1)//e, q) != 1
    u, bits = 1, 0
    for j in range(d):
        bits ^= ((a*min(u, q-u)//q) & 1) << (j % e)
        u = u*a % q
    residue = rem(bits, phi(e))
    assert residue
    print("q, a, h, e, least nonzero exponent mod Phi_e:",
          q, a, h, e, (residue & -residue).bit_length()-1)


def inverse(t, modulus):
    u, v, i, j = modulus, t, 0, 1
    while v:
        d = u.bit_length()-v.bit_length()
        if d < 0:
            u, v, i, j, d = v, u, j, i, -d
        u ^= v << d
        i ^= j << d
    assert u == 1
    return rem(i, modulus)


def compare(q, m):
    # Test the full digit formula, including powers of two in h.
    # Predicted value from floors and differences.
    n = m*q
    a, d, h = data(q)
    log = {pow(a, j, q): j for j in range(2*d)}
    predicted = [0]*h
    shift = 1 - (log[3] if m % 3 == 0 else 0)
    for j in range(d):
        u = pow(a, j, q)
        if a*min(u, q-u)//q % 2:
            for k in range(log[3]):
                predicted[(j + k + shift) % h] ^= 1
    for r, v in factorint(m).items():
        assert v == 1 and r != q
        if r != 3:
            predicted = [c ^ predicted[(j+log[r%q]) % h] for j, c in enumerate(predicted)]
    modulus = phi(n)
    # Direct sum of individual local digits over the unit lifts modulo sign.
    direct = 0
    basis = 0
    for j in range(1, n//2+1):
        if gcd(j, n) == 1 and log[j%q] % h == 0:
            direct ^= inverse(1 ^ (1 << j) ^ (1 << (n-j)), modulus)
    for i in range(1, d+1):
        if predicted[log[i] % h]:
            basis ^= (1 << (i*m)) ^ (1 << (n-i*m))
    assert direct == rem(basis, modulus), (q, m, predicted)
    return predicted


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for q, e in [(31, 3), (43, 3), (127, 9), (683, 31), (8191, 315), (87211, 1615)]:
        test(q, e)
    count = 0
    for q in primerange(5, 400):
        for m in [1, 3, 5, 7, 15, 35]:
            if m*q <= 2500 and m % q:
                compare(q, m)
                count += 1
    print(count, 'direct digit identities verified')
    assert all(pow(r, 10, 31) != 1 for r in [3, 5, 7])
