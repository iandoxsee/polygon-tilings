"""Even centers via the trace basis, independent of the Newton computation."""
from math import isqrt


def prime(p):
    return p > 1 and all(p % j for j in range(2,isqrt(p)+1))


def rank(rows):
    basis = {}
    for r in rows:
        while r:
            j = r.bit_length()
            if j not in basis:
                basis[j] = r
                break
            r ^= basis[j]
    return len(basis)


def check(p):
    d = (p-1)//2

    def fold(i):
        return min(i%p,(-i)%p)

    def eta(i):
        return (1 << fold(i)) >> 1

    orbit = [fold(pow(2,j,p)) for j in range(d)]
    if len(set(orbit)) < d:
        return None
    assert d%4 == 2
    one = (1 << d)-1

    def inverse(c):
        support = [i for i in range(1,d+1)
                   if (i%4 in (2,3) if c == 0 else i%3 == 3-p%3)]
        B = sum(eta(i) for i in support)
        prod = B*c
        for i in support:
            prod ^= eta(i-1)^eta(i+1)
        assert prod == one
        return [sum(eta(i*a) for i in support) for a in orbit]

    for c in [0,1]:
        A = inverse(c)
        if c == 0 and rank(A+[one]) != d:
            return False
        h = [(A[0]&a).bit_count()%2 for a in A]
        assert h[2] == 1
        if not h[0]:
            assert c == 1 and p%12 == 1
            k = orbit.index(12)
            assert k%2 == 0 and h[k] == 0
        assert rank(a^A[i%2] for i,a in enumerate(A))*2 > d
        # Explicit quartet 0,1,j,j+1 in Frobenius exponents.
        assert any(((A[0]^A[1]) & (A[j]^A[j+1])).bit_count()%2
                   for j in range(2,d-1))
    return True


if __name__ == '__main__':
    passed = []
    failed = []
    for p in range(21,2501,8):
        if prime(p):
            ok = check(p)
            if ok is True:
                passed.append(p)
            elif ok is False:
                failed.append(p)
    print("Passed", len(passed), "first", passed[:5], "last", passed[-1])
    print("Single place but rank failed", failed)

