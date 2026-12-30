"""Exact finite checks in the moving quartet argument. Python 3.10+."""


def overlap(p, t, m):
    """Binary overlap of a sign mask with its m-th dilation."""
    d = p // 2
    support = set(range(1, d + 1, 2) if t == 2 else range(p // 3 + 1, d + 1))
    return sum(min(j*m % p, -j*m % p) in support for j in support) % 2


def floor_count(p, t, m):
    if t == 2:
        def odd(n):
            return (n + 1) // 2
        return sum(odd((i+2)*p // (2*m)) - odd(i*p // (2*m))
                   for i in range(1, m, 4)) % 2
    return sum(((3*i+2)*p // (3*m)) - ((3*i+1)*p // (3*m))
               for i in range(m // 3, m // 2)) % 2


def residue_proof():
    for t, period, ms in ((2, 32, (4, 8)), (3, 72, (6, 12))):
        for p in range(1, period, 2):
            if t == 3 and p % 3 == 0:
                continue
            D = overlap(p, t, 1)
            x, y = (overlap(p, t, m) for m in ms)
            assert [x,y] == [floor_count(p, t, m) for m in ms]
            if t == 2:
                assert not D or x
                assert D or not y
            else:
                assert x == D and (D or not y)
        print(f't = {t}, all residues checked modulo {period}')


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            b = x.bit_length()
            if b not in basis:
                basis[b] = x
                break
            x ^= basis[b]
    return len(basis)


def check_vectors(p, t):
    """Compute 1/(eta_1+t-2) in the orthonormal eta basis."""
    d = p // 2

    def norm(j):
        return min(j % p, -j % p)

    # eta_0=0 and eta_{d+1}=eta_d.  The target 1 is the sum
    # of ALL the basis traces, so every right hand side is 1.
    for a in (0, 1):
        X = [0, a]
        for k in range(1, d+1):
            X.append(1 ^ X[k-1] ^ ((t-2) & X[k]))
        if X[d] == X[d+1]:
            break
    else:
        raise AssertionError('No inverse')

    def vec(h):
        return sum(1 << (norm(j*h)-1) for j in range(1, d+1) if X[j])
    vectors = [0]+[vec(h) for h in range(1, d+1)]

    def parity(i, j):
        return (vectors[i]&vectors[j]).bit_count() % 2

    for m in range(1,d+1):
        assert parity(1,m) == overlap(p,t,m)

    rows = [sum(parity(i,j)<<j for j in range(1,d+1)) for i in range(1,d+1)]
    for b in range(3, d+1):
        for f in range(3, d+1):
            if b == f:
                continue
            if parity(1,2)^parity(1,f)^parity(b,2)^parity(b,f):
                return (1,b,2,f), rank(rows)
    return None, rank(rows)


if __name__ == '__main__':
    from math import isqrt
    residue_proof()
    for p in range(17, 500):
        if all(p % j for j in range(2, isqrt(p)+1)):
            row = [check_vectors(p,t) for t in (2,3)]
            inert = all(pow(2,j,p) not in (1,p-1) for j in range(1,p//2))
            for quartet, r in row:
                if inert and r > 2:
                    assert quartet is not None
            if p in (17,19,23,59,107):
                print(p, *row)
