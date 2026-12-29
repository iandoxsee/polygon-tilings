"""Independent integer audit of the mixed 2^b p^a mask reduction.

Run python3 -B audit_binary_lift.py. No third-party packages. No analytic
assumptions on angles. Each possible nonintegral angle cell is included.
The program tests the consequences of sampling and the real sign identities.
It does not test reciprocity, field arithmetic, or survival of witnesses.
"""
from collections import Counter
from math import isqrt


def fold(j, n):
    return min(j % n, -j % n)


def J(y, p):
    return int(p < 3 * (y % p) < 2 * p)


def prime_checks(p, counts):
    h, s, t = p // 2, p // 3, p // 6
    S = [sum(J(x*j, p) for j in range(1, s+1)) % 2 for x in range(p)]
    T = [sum(J(x*j, p) for j in range(1, t+1)) % 2 for x in range(p)]
    mixed = [S[x] ^ S[2*x % p] for x in range(p)]
    odds = [S[x] ^ T[2*x % p] for x in range(p)]
    for x in range(1, p):
        # Transpose the rectangle of pairs with j<=s, |xj|<=t.
        assert mixed[x] == ((s+t) % 2 ^ T[pow(x, -1, p)])
        assert odds[x] == sum(J(x*j, p) for j in range(1, s+1, 2)) % 2
        counts["transpose"] += 1
    # Construct inputs where the two candidate functions change under doubling.
    de = (t+(t % 2)) & -(t+(t % 2))
    count = (s+1)//2
    do = 2 if count % 2 else 4*(count & -count)
    assert T[1] == 0 and T[pow(de, -1, p)] == 1
    assert odds[1] == 0 and odds[pow(do, -1, p)] == 1
    assert mixed[1] != mixed[de % p]
    for word in (mixed, odds):
        assert any(word[x] != word[x*2 % p] for x in range(1, h+1))
        counts["noninvariant"] += 1
    return mixed, odds


def ranks(n, p):
    # Number of odd units strictly below n/2 and at most k, for every k.
    out = [0]
    for k in range(1, n//2):
        out.append(out[-1]+int(k % 2 and k % p != 0))
    return out


def mask_checks(p, f, b, mixed, odds, counts):
    N = (2**b)*f
    M = N//2
    rn, rm = ranks(N, p), ranks(M, p)
    even_targets = {0, rn[-1], rn[N//4]}
    odd_targets = {rn[N//6], rn[N//3]}
    assert len(even_targets) == 3 and len(odd_targets) == 2
    # K=floor(N theta/pi). A midpoint N theta/pi=K+1/2 gives the
    # same sampled floors throughout each open cell.
    for K in range(N//2):
        if b == 2:
            sampled = abs(2*K+1-2*f)//4
            good_even = sampled in (0, f//2)
            good_odd = sampled == f//6
        else:
            sampled = min(K, N//2-1-K)
            good_even = rm[sampled] in (0, rm[-1])
            good_odd = rm[sampled] == rm[M//3]
        if good_even:
            assert rn[K] in even_targets
            counts["sampled_even"] += 1
        if good_odd:
            assert rn[K] in odd_targets
            counts["sampled_odd"] += 1
        counts["cells"] += 1

    # Choose a single r by CRT. Its sign at a positive unit j is floor(rj/N).
    # Aggregate actual signs on each fiber of N -> M -> p.
    d = 2**(b+1)
    r = 1+d*((2*pow(d, -1, p)) % p)
    assert r % p == 3 and r % d == 1
    fiber = [0]*(p//2+1)
    for j in range(1, M//2, 2):
        if j % p == 0:
            continue
        k = M-j
        for z in (j, k):
            quarter = (4*z < N) ^ (4*fold(3*z, N) < N)
            middle = N < 6*z < 2*N
            assert quarter == (6*j > M)
            assert middle == (3*j > M)
            counts["mask_positions"] += 1
        bit = (r*j//N ^ r*k//N) & 1
        assert bit == (r*j//M) & 1
        fiber[fold(j, p)] ^= bit
        counts["first_norm"] += 1
    half = pow(2, -1, p)
    for j in range(1, p//2+1):
        assert fiber[j] == J(j, p) ^ J(j*half, p)
        counts["second_norm"] += 1
    assert sum(fiber) % 2 == 0

    # Directly aggregate each prefix by residue. Its complement has the
    # same pairing with a translate of fiber since the full pairing is zero.
    for c in (6, 3):
        prefix = [0]*(p//2+1)
        all_units = [0]*(p//2+1)
        for j in range(1, M//2, 2):
            if j % p:
                all_units[fold(j, p)] ^= 1
                if c*j < M:
                    prefix[fold(j, p)] ^= 1
        word = odds if c == 6 and b == 2 else mixed
        found = False
        for x in range(1, p//2+1):
            direct = total = pair = 0
            for j in range(1, p//2+1):
                u = fold(x*j, p)
                direct ^= prefix[j]*J(u, p)
                total ^= all_units[j]*fiber[u]
                pair ^= prefix[j]*fiber[u]
            assert not total and direct == word[x]
            assert pair == word[x] ^ word[x*half % p]
            found |= bool(pair)
            counts["translations"] += 1
        assert found
        counts["rejected_masks"] += 1
    counts["conductors"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    counts = Counter()
    for p in range(7, 200, 2):
        if any(p % i == 0 for i in range(2, isqrt(p)+1)):
            continue
        counts["primes"] += 1
        mixed, odds = prime_checks(p, counts)
        f = p
        while 4*f <= 16384:
            for b in range(2, 11):
                if (2**b)*f <= 16384:
                    mask_checks(p, f, b, mixed, odds, counts)
            f *= p
    print(dict(sorted(counts.items())))
