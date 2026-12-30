"""Finite residue proof for q = 4p +/- 1. Python 3.10+, no dependencies."""
from functools import lru_cache
from math import gcd, isqrt

N = 30
TESTS = [(a, b) for a in range(1, N + 1)
         for b in range(1, N + 1) if N % (a * b) == 0]


def branches(e):
    # L = 4J+i, D = A p + B J + C. Omit trivial lengths.
    if e == 1:
        return [(1, 1, 0, 0), (3, 1, 0, 0),
                (0, 1, -2, -1), (1, 2, -2, -1), (2, 1, 2, 1), (3, 0, 2, 1)]
    return [(0, 1, 0, -1), (2, 1, 0, -1),
            (0, 0, 2, 0), (1, 1, 2, 0), (2, 2, -2, -2), (3, 1, -2, -2)]


def prefix(q, k, a, b):
    """Sum of floor((a+cq)j/(bq)) mod 2, with (a+cq)/b odd."""
    c = (b-a) * pow(q, -1, 2*b) % (2*b)
    # Cut where floor(aj/q) changes. A block of length 4b has even sum.
    out = 0
    for t in range(a*k//q + 1):
        lo = t*q//a
        hi = min(k, (t+1)*q//a)
        for j in range(lo + 1, lo + 1 + (hi-lo) % (4*b)):
            out ^= ((c*j + t)//b) & 1
    return out


def sieve(e):
    counts = [0, 0, 0]
    for p in range(2*N):
        if gcd(p*(4*p+e), 2*N) != 1:
            continue
        # q0 realizes the required residue and leaves room in every cell.
        q0 = 4*(16*N*N + p)+e

        @lru_cache(None)
        def vector(residue, cell, h):
            low = cell*q0//N + 1
            x = low + (residue-low) % (2*N*h)
            assert N*x//q0 == cell
            base = prefix(q0, x, 1, h)
            return tuple(prefix(q0, x, a, h*b) ^ base for a, b in TESTS)

        for i, A, B, C in branches(e):
            offset = 4*C-A*e-B*i
            assert abs(offset) <= 5
            for J in range(2*N):
                L, D = 4*J+i, (A*p+B*J+C) % (2*N)
                for ell in range(N//2):
                    lo = A*N+B*ell+min(0, B)-(offset < 0)
                    hi = A*N+B*ell+max(0, B)+(offset > 0)
                    for d in range(max(0, lo//4), min(N//2-1, hi//4)+1):
                        counts[0] += 1
                        if vector(D, d, 1) != vector(L, ell, 4):
                            continue
                        if (A, B) == (0, 2) and ell <= 5 and d <= 3:
                            counts[1] += 1
                        elif (A, B) == (1, 2) and ell >= 12 and d >= 13:
                            counts[2] += 1
                        else:
                            raise AssertionError((e, p, J, i, A, B, C, ell, d))
    return counts


def prime(n):
    return n >= 2 and all(n % a for a in range(2, isqrt(n)+1))


def direct(limit):
    # Independent test at q <= limit. Use actual sine values as floor bits
    # at each opposite pair. Never use branch or residue reductions to exclude.
    pairs = tested = 0
    for q in range(7, limit+1, 2):
        e = 1 if q % 4 == 1 else -1
        p = (q-e)//4
        if p < 5 or not prime(p) or not prime(q):
            continue
        pairs += 1
        h = q//2
        masks = []
        for r in range(1, 2*q, 2):
            if r != q:
                masks.append(sum((r*j//q % 2) << j for j in range(1, h+1)))
        F = 0
        for K in range(1, p*q//2):
            J, r = divmod(K, q)
            L, t = divmod(K, p)
            D = min(r, q-1-r)
            if r and t:
                F ^= 1 << min(r, q-r)
            if min(t, p-1-t) != J:
                continue
            if D not in (0, h) and L not in (0, h):
                assert any(L == 4*J+i and D == A*p+B*J+C
                           for i, A, B, C in branches(e))
            tested += 1
            assert any((F & m).bit_count() % 2 for m in masks), (p, q, K)
    print("direct through q =", limit, "pairs, interior cutoffs:", pairs, tested)


if __name__ == "__main__":
    assert len(TESTS) == 27
    direct(150)
    direct(1000)
    for e in (1, -1):
        print("sign", e, "tested, low, high:", *sieve(e))
