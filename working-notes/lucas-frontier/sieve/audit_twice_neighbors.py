"""Check the two projections directly, independently of the remainder table."""
from math import isqrt


def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n) + 1))


def bit(x, q):
    return int(q < 3 * (x % q) < 2 * q)


def check(p, q):
    H, h = p * q // 2, q // 2
    # Toggle opposite pairs directly as each new unit is added.
    masks = [sum(bit(2 * i, q) << i for i in range(1, h + 1))]
    u = 1
    while True:
        masks.append(sum(bit(u * i, q) << i for i in range(1, h + 1)))
        u = (u * ((q + 1) // 2)) % q
        if u == 1 or (1 << (len(masks)-1)) > q:
            break
    all_pairs = (2 << h) - 2
    A = B = checks = 0
    for k in range(1, H + 1):
        a, b = k % p, k % q
        if a and b:
            A ^= 1 << min(a, p - a)
            B ^= 1 << min(b, q - b)
        if k == H:
            assert A == B == 0
        elif not A:
            checks += 1
            assert B == all_pairs or any((B & m).bit_count() % 2 for m in masks), (p, q, k)
    return checks


if __name__ == "__main__":
    pairs = counts = 0
    for p in range(5, 1001, 2):
        if prime(p):
            for q in (2 * p - 1, 2 * p + 1):
                if prime(q):
                    pairs += 1
                    counts += check(p, q)
    print(f"{pairs} prime pairs, {counts} interior cutoffs passing the p test")
