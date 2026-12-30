"""Check the overlap multipliers directly for every pair 5 <= p <= 43, p < q < p^2.

No Lucas values or signature conditions at p are assumed in this finite audit.
"""
from math import gcd, isqrt


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def first_multiplier(p, i, n):
    if i % 2:
        z = 1
    elif i == p - 1:
        z = 2
    else:
        z = (p + 1 + i) // (i + 1)
    return (z - p) * pow(z, -1, n) % n


def last_multiplier(p, i, n):
    if (p, i) == (7, 3):
        return 5
    z = 1
    if i % 4 in (0, 3):
        b = i + (1 - i) % 4
        while b * (2 * p - z) > 2 * i * p - 1:
            z += 2
    return (z - 2 * p) * pow(z, -1, n) % n


def count_hits(lo, hi, u, n):
    # Positive representatives of the original prefix or its final complement.
    # No change of variable to a short list of odds is made here.
    assert gcd(u, n) == 1
    total = 0
    for x in range(lo, hi + 1):
        y = u * x % n
        if lo <= min(y, n - y) <= hi and gcd(x, n) == 1:
            total += 1
    return total


def audit(p, q):
    n = p * q
    H = n // 2
    front = back = 0
    if q % p not in (1, p - 1):
        # Directly compare the sets in the smaller-prime projection.
        projected = set()
        for j in range(1, p // 2):
            y = j * q % p
            projected.add(min(y, p - y))
            assert max(projected) > j, (p, q, j)
    # K has to be 0 or -1 mod p in the first block and p//2 in the last.
    for k in range(1, q):
        if k % p not in (0, p - 1):
            continue
        i = (k + 1) // p
        u = first_multiplier(p, i, n)
        assert count_hits(1, k, u, n) % 2, (p, q, k)
        front += 1
    for k in range((p // 2) * q, H):
        if k % p != p // 2:
            continue
        i = (H - k) // p
        u = last_multiplier(p, i, n)
        assert count_hits(k + 1, H, u, n) % 2, (p, q, k)
        back += 1
    return front, back


if __name__ == "__main__":
    pairs = front = back = 0
    for p in range(5, 44, 2):
        if prime(p):
            for q in range(p + 2, p * p, 2):
                if prime(q):
                    a, b = audit(p, q)
                    front += a
                    back += b
                    pairs += 1
    print(f"{pairs} prime pairs, {front} first-block and {back} last-block cutoffs")
