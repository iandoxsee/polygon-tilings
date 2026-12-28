"""Independently check the formal parameter using the chord law.
Run python3 replay.py from this directory. Only the arithmetic and
test fixtures are shared with local.py. No division polynomial is used here.
"""

import local as field


def lift_component(e, x, y):
    # Orthogonal idempotent e selects one component of O/(p^2).
    p, mod = field.p, field.m
    a, b = field.P, field.Q
    nil = field.zero

    def inverse(z):
        # z is a unit on our component. Set the other components to 1.
        return field.inv((e * z + (1 - e)) % mod) * e % mod

    x, y = e * x % mod, e * y % mod
    # Try divisors of M. At the exact residue order all intermediate
    # additions in the binary chain are finite, with a vertical last chord.
    from math import isqrt

    divisors = set()
    for i in range(1, isqrt(field.M) + 1):
        if field.M % i == 0:
            divisors.update([i, field.M // i])
    for d in sorted(divisors, reverse=True):
        u, v = x, y
        n = 1
        for op in "".join("DA" if bit == "1" else "D" for bit in bin(d)[3:]):
            if op == "D":
                c, h = u, v
                A = 3 * u * u + 2 * a * u + e * b
                B = 2 * v
                n *= 2
            else:
                c, h = x, y
                A = v - h
                B = u - c
                n += 1
            if B % p == nil:
                if A % p == nil or field.M % n:
                    break
                # X_new = S/B^2 and Y_new = T/B^3. The resulting
                # parameter is additive mod p^2 in the reduction kernel.
                S = (A * A - (a + u + c) * B * B) % mod
                T = (A * (c * B * B - S) - h * B**3) % mod
                z = -B * S * inverse(T) % mod
                return (field.M // n) * z % mod
            k = A * inverse(B) % mod
            u = (k * k - e * a - u - c) % mod
            v = (k * (c - u) - h) % mod
            assert (v * v - u * (u * u + a * u + b)) % mod == nil
    raise AssertionError("multiple did not reduce to infinity")


def idempotents(p):
    # p is unramified. Use successive Frobenius powers to produce
    # a nontrivial component if the power-basis polynomial splits.
    one, zero = field.one, field.zero
    if (p, field.rel) not in [
        (5, (-1, 8, -20, 16)),
        (13, (-1, 8, -20, 16)),
        (19, (-1, 7, -14, 8)),
    ]:
        return [one]
    u = field.A(0, 1)
    t = ((u**p) % p + u) % p
    if not any(t[1:]):
        t = ((u**p) % p * u) % p
    for i in range(p):
        e = (t - i) ** (p - 1) % p
        if e != one and e != zero and (e * e - e) % p == zero:
            f = (3 * e * e - 2 * e**3) % (p * p)
            assert (f * f - f) % (p * p) == zero
            return [f, 1 - f]
    raise AssertionError("failed to split residue ring")


original = field.logP
components = {}
count = 0


def by_chords(x, y):
    global count
    key = (field.rel, field.p)
    if key not in components:
        components[key] = idempotents(field.p)
    Z = sum(lift_component(e, x, y) for e in components[key]) % field.m
    assert Z % field.p == field.zero
    result = field.A(*(i // field.p for i in Z))
    assert result == original(x, y)
    count += 1
    return result


if __name__ == "__main__":
    field.logP = by_chords
    for row in [
        (15, 0, 7, 2480),
        (15, 1, 7, 2480),
        (16, 0, 5, 644),
        (20, 0, 7, 2420),
        (20, 1, 7, 2420),
        (24, 0, 5, 24),
        (24, 1, 13, 1584),
        (30, 0, 7, 2448),
        (30, 1, 19, 2688),
    ]:
        field.check_row(*row)
    import eleven

    print(count, "quartic scalar multiplications agreed.")
    count = 0
    eleven.check()
    print(count, "quintic scalar multiplications agreed.")
    import thirteen

    count = 0
    thirteen.check()
    print(count, "sextic scalar multiplications agreed.")
    import paired

    count = 0
    paired.check()
    print(count, "additional scalar multiplications agreed.")
    import primepower

    count = 0
    primepower.check()
    print(count, "degree eight and nine scalar multiplications agreed.")
