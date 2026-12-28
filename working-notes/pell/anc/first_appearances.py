"""Exact check of odd first appearances through 8192. Python 3.10+.

Only the recurrence, integer gcd, and integer square roots are needed.
No factorization of Pell terms or reciprocity computations are used.
"""
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")


def distinct_primes(value):
    """List all prime divisors of a positive integer by trial division."""
    divisor = 2
    while divisor * divisor <= value:
        if value % divisor == 0:
            yield divisor
            while value % divisor == 0:
                value //= divisor
        divisor += 1
    if value > 1:
        yield value


def new_part(pell, n):
    """Remove every prime of P_n occurring at any earlier positive index."""
    remaining = pell[n]
    for p in distinct_primes(n):
        earlier = pell[n // p]
        # Remove all copies, including excess valuation at the current index.
        while (common := gcd(remaining, earlier)) > 1:
            remaining //= common
    return remaining


def main():
    limit = 8192
    pell = [0, 1]
    for _ in range(2, limit + 1):
        pell.append(2 * pell[-1] + pell[-2])

    squares = {}
    for n in range(3, limit + 1):
        part = new_part(pell, n)
        assert part % 2 == 1 and pell[n] % part == 0
        if n <= 128:
            # Direct comparison with every preceding term for this prefix.
            direct = pell[n]
            for earlier in pell[1:n]:
                while (common := gcd(direct, earlier)) > 1:
                    direct //= common
            assert direct == part
        if isqrt(part)**2 == part:
            squares[n] = part

    assert squares == {7: 169, 30: 961}
    print(f"Indices 3 through {limit}. Square new parts {squares}")
    print("Full earlier-term comparison through index 128 passed")


if __name__ == "__main__":
    main()
