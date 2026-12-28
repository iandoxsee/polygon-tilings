"""Numerical check of the free-strip susceptibility maximum. No fitting."""
from math import cos, exp, log, pi, sqrt


def peak(k):
    n = k + 1
    c = [cos(pi * j / n) for j in range(1, k // 2 + 1)]

    def derivative(h):
        x = exp(h)
        return sum(y * (1 - 2 * y * y) / (1 + y * y) ** 2.5
                   for y in (x * a for a in c))

    lo, hi = -0.5, 0.5
    assert derivative(lo) > 0 > derivative(hi)
    for _ in range(55):
        mid = (lo + hi) / 2
        if derivative(mid) > 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


if __name__ == "__main__":
    A = pi / (4 * sqrt(2))
    print("width   stationary x    n*h     n^2*(h-A/n)    predicted limit")
    for k in (12, 13, 40, 41, 100, 101, 400, 401, 1600, 1601):
        n = k + 1
        h = peak(k)
        b = pi ** 2 * (5 / 64 - (1 / 6 if k % 2 else -1 / 12))
        print(f"{k:5d}   {exp(h):.9f}   {n*h:.6f}   {(n*h-A)*n:11.7f}   {b:11.7f}")
