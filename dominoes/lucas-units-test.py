"""Trace approximations for primitive Lucas factors with radical q or 2q."""
from fractions import Fraction
from math import comb, isqrt


def check(P, Q):
    # U uses the original sign. V supplies traces for positive |P|.
    U = [0, 1]
    V = [2, abs(P)]
    for _ in range(7000):
        U.append(P*U[-1]-Q*U[-2])
        V.append(abs(P)*V[-1]-Q*V[-2])
    tested = 0
    for q in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        for R, sign in ((q, 1), (2*q, -1)):
            for v in (q, 2*q, q*q, 32, 64):
                if v < max(17, q) or (R == q and v % 2 == 0) or R*v >= len(U):
                    continue
                h = (q-1)//2
                H = h//2
                sigma = sign*Q**v
                num, den = abs(U[R*v]), abs(U[R*v//q])
                if R == 2*q:
                    num *= abs(U[v])
                    den *= abs(U[R*v//2])
                C, remainder = divmod(num, den)
                assert not remainder and isqrt(C)**2 != C
                D = sum(Fraction(sigma**j*comb(2*j, j), 4**j) *
                        (V[v*(h-2*j)] if h != 2*j else 1) for j in range(H+1))
                margin = Fraction(1, 4**H)
                assert (D-margin)**2 < C < (D+margin)**2 and D**2 != C
                tested += 1
    return tested


if __name__ == "__main__":
    cases = [(1, -1), (2, -1), (3, 1), (4, 1), (5, -1), (-1, -1), (-3, 1)]
    count = sum(check(P, Q) for P, Q in cases)
    assert count == 329
    print(count, "exact comparisons")
