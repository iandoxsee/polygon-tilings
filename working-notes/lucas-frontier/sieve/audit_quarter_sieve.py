"""Exact residue check for quarter-sieve.md. No primality test is needed."""
from math import gcd


def parities(p, z, delta, m, d):
    b = pow(8, -1, p)
    u = m * pow(8*d, -1, p) % p
    v = (u+b) % p
    J = (2*p+delta)//8
    W = sum(J < i*v % p < p-J for i in range(1, max(delta, -delta-1)+1))
    total = 0
    # Including a divisible by p adds a constant independent of m,d.
    for s in (1, 2, 3, 5, 6, 7):
        length = ((s - z*s % 8)*b) % p
        total += sum(0 < (u*a + s*b) % p <= length
                     for a in range(s, 2*p+delta+1, 8))
    return total % 2, (total + W) % 2


def survivors(M, prior=None):
    period = 16*M
    tests = [(m, d) for d in range(1, 14) for m in range(-13, 14)
             if m and m != -d and gcd(m,d)==1 and M % (m*d)==0]
    tests.sort(key=lambda a: abs(a[0]) + a[1])
    for p in range(2049, 2049+period, 2):
        if gcd(p, M) != 1:
            continue
        for z in (3, 7):
            for delta in (-4, -3, -2, 1, 2, 3):
                active = {i for i in (0, 1) if prior is None or
                          (p % 384, z, delta, i) in prior}
                if not active:
                    continue
                ref = parities(p, z, delta, 1, 1)
                for m, d in tests:
                    val = parities(p, z, delta, m, d)
                    active = {i for i in active if val[i] == ref[i]}
                    if not active:
                        break
                for i in active:
                    yield p % period, z, delta, i


if __name__ == "__main__":
    first = set(survivors(24))
    print(sorted(first), flush=True)
    assert first == {(r,z,t,i) for r in (13,205) for z,t,i in
                     [(3,-2,1), (7,1,0), (7,2,0)]}
    second = set(survivors(312, first))
    print(sorted(second))
    assert not second
