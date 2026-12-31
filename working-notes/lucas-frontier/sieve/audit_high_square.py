"""Independent exact checks of the high-square Lucas result, Python 3.

No project imports, factorization of Lucas terms, or floating-point tests.
Ian Doxsee used Astra 6.3 extensively.
"""
from collections import Counter
from math import gcd, isqrt, prod

END = 64
HARD = (81, 125, 128, 210, 243, 256, 385, 512, 625, 720, 900, 1024, 1155, 2187, 2310)


def square(a):
    return isqrt(a)**2 == a


def fresh(a, old):
    """Remove every power of every prime dividing old."""
    assert a > 0 and old > 0
    while (d := gcd(a, old)) > 1:
        a //= d
        old = d
    return a


def direct(p, v, last):
    """Test the literal recurrence against the discriminant and all earlier terms."""
    q = v*v
    blocked = p*p-4*q
    a, b = 0, 1
    for n in range(1, last+1):
        yield n, b, fresh(abs(b), blocked)
        blocked *= abs(b)
        a, b = b, p*b-q*a


def matrix_term(p, v, n):
    """Independent 2 by 2 matrix power for large composite indices."""
    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)
    r, t = (1, 0, 0, 1), (p, -v*v, 1, 0)
    while n:
        if n & 1:
            r = mul(r, t)
        t = mul(t, t)
        n //= 2
    return r[2]


def divisor_test(p, v, n):
    # Strong divisibility for coprime Lucas pairs reduces the check to
    # proper divisors of n. Compare with the literal test at small n.
    earlier = prod(abs(matrix_term(p, v, j)) for j in range(1, n) if n % j == 0)
    a = matrix_term(p, v, n)
    return n, a, fresh(abs(a), earlier*(p*p-4*v*v))


def cases(mult, dq, dw):
    # Exactly the three ways to distribute the squarefree part 1 or 3.
    for u in range(1, 22, 2):
        v = mult*dq*u*u
        for z in range(1, 182, 2):
            p = dw*z*z-2*v
            if p > 2*v and gcd(p, v) == 1:
                assert v*(p+2*v) == mult*(dq*dw)*(u*z)**2
                assert (v % 16 == 8) == (mult == 8)
                assert (p % 4 == 3) == (dw == 3)
                assert square(p+2*v) == (dw == 1)
                yield p, v


def main():
    counts, examples, early = Counter(), {}, Counter()
    for mult, cut in [(4, 7), (8, 13)]:
        for dq, dw in [(1, 1), (3, 1), (1, 3)]:
            pairs = sorted(cases(mult, dq, dw))
            assert pairs
            outside = 0
            for p, v in pairs:
                # An integer representation as a second sample would
                # require |P|+2v or |P|-2v to be square.
                neither = not square(p+2*v) and not square(p-2*v)
                if dw == 3:
                    assert neither
                    outside += 1
                for n, a, rem in direct(p, v, END):
                    if n >= cut:
                        assert not square(rem), (p, v, n, rem)
                        counts["tail"] += 1
                        if neither:
                            counts["neither"] += 1
                    elif n >= 2 and square(rem):
                        early[mult, n] += 1
                        examples.setdefault((mult, n), (p, v, a, rem))
                    if n in (cut, 27, 48, END):
                        assert divisor_test(p, v, n) == (n, a, rem)
                        counts["cross"] += 1
            for p, v in [pairs[0], pairs[-1]]:
                for n in HARD:
                    assert not square(divisor_test(p, v, n)[2]), (p, v, n)
                    counts["large"] += 1
            counts["pairs"] += len(pairs)
            counts["outside"] += outside
            print("mult, dq, dw, pairs, neither square", mult, dq, dw, len(pairs), outside)
    # These prove that in general neither n=2 nor n=4 works.
    assert examples[4, 2][3] == 289
    assert examples[8, 4][3] == 31**2
    # Dropping coprimality fails even at the exact cutoff. Scaling by
    # U_cut makes every prime of the new U_cut old, preserving the
    # squarefree part of v*(P+2v), the sign and the valuation of v.
    for p, v, cut in [(19, 4, 7), (59, 8, 13)]:
        d = matrix_term(p, v, cut)
        assert d > 1 and d % 2 == 1 and gcd(d*p, d*v) == d
        assert (d*v)*(d*p+2*d*v) == d*d*(v*(p+2*v))
        assert list(direct(d*p, d*v, cut))[-1] == (cut, d**cut, 1)
        print("counterexample without coprimality, cutoff, scaling factor", cut, d)
    print("below-cutoff failures", dict(early))
    print("examples (P, v, U_n, fresh part)", examples)
    print("all exact checks passed", dict(counts))


if __name__ == "__main__":
    main()
