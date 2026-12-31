"""Finite checks for short-signatures.md. No floating-point angle decisions."""
from itertools import combinations
from math import gcd


def grid(n):
    return [a for a in range(1, n // 2 + 1) if gcd(a, n) == 1]


def fold(a, n):
    return min(a % n, -a % n)


def signs(n, P, Q):
    # Here P>0 and P^2/Q-2 is nonintegral, ruling out torsion.
    assert 0 < P * P < 4 * Q and P * P % Q and gcd(P, Q) == 1
    assert Q % 4 != 2 and n > 6
    # sign(U_k)=sign(sin(pi*k*theta)); count crossings up to k=n.
    prev, cur, cutoff = 0, 1, 0
    for _ in range(1, n):
        prev, cur = cur, P * cur - Q * prev
        assert cur
        cutoff += prev * cur < 0

    def reference(j):
        if Q % 4 == 0:
            return False
        if P % 2 == 0:
            return Q % 4 == 1
        return 3 * j < n if Q % 4 == 1 else 6 * j > n

    return [int((fold(a, n) <= cutoff) ^ reference(fold(a, n))) for a in range(n)]


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            j = x.bit_length()
            if j not in basis:
                basis[j] = x
                break
            x ^= basis[j]
    return len(basis)


def check(n, G, F, blocks):
    # Two constructions: sum translated binary rows, or translate the
    # summed word. Also check that a disjoint h-difference lies in
    # the original span. This tests linear algebra, not arithmetic lifts.
    rows = {a: sum(F[a*x % n] << i for i, x in enumerate(G)) for a in G}
    count = vanished = 0
    minimum = len(G)
    for S in blocks:
        assert len(set(S)) == len(S) and set(S) <= rows.keys()
        out = {}
        for i in G:
            z = 0
            for a in S:
                z ^= rows[fold(i*a, n)]
            out[i] = z
        H = [sum(F[x*a % n] for a in S) % 2 for x in range(n)]
        assert all(out[i] == sum(H[i*x % n] << k for k, x in enumerate(G)) for i in G)
        r = rank(out.values())
        for h in G:
            if all(fold(h*a, n) not in S for a in S):
                rh = rank(out[i] ^ out[fold(i*h, n)] for i in G)
                assert rh <= r
                break
        if n >= 200:
            # Additive columns need oriented representatives. Reject a column
            # if any corner is a nonunit. Include all subset sums with repeats.
            corners = [0]
            for a in S:
                corners += [(z + 6*pow(a, -1, n)) % n for z in corners]
            columns = []
            for x in range(n):
                if all(gcd(x+z, n) == 1 for z in corners):
                    column = 0
                    for z in corners:
                        column ^= out[fold(x+z, n)]  # symmetry H(ix) = H(xi)
                    columns.append(column)
            assert rank(columns) <= r
        count += 1
        vanished += r == 0
        minimum = min(minimum, r)
    return count, vanished, minimum


def main():
    pairs = [(1, 4), (2, 5), (1, 3), (1, 5)]
    total = zeros = 0
    for n in range(13, 46):
        G = grid(n)
        for P, Q in pairs:
            blocks = [(1,)+t for k in range(3) for t in combinations(G[1:], k)]
            c, z, _ = check(n, G, signs(n, P, Q), blocks)
            total += c
            zeros += z
    assert (total, zeros) == (6104, 38)
    print('Small normalized sums:', total, 'zero ranks:', zeros)
    for n in [231, 315, 512, 625, 1001, 1155]:
        G = grid(n)
        s = G[1]
        # A short rational relation with inverse s, plus unrelated directions.
        S = (1, s, fold(pow(s, -1, n), n))
        blocks = [S, (1, G[len(G)//3], G[-1]), S + (G[len(G)//2],)]
        checks = [check(n, G, signs(n, P, Q), blocks) for P, Q in pairs]
        assert min(c[2] for c in checks) >= 38
        print(n, 'minimum ranks:', [c[2] for c in checks])
    for a in range(2, 10):
        n = 3**a
        h = 1 + n//3
        assert len({fold(pow(h, i, n), n) for i in range(3)}) == 3
        assert all(sum(3*fold(j*h**i, n) < n for i in range(3)) == 2 for j in grid(n))
    print('Three-term cancellation at cutoff 1/3: verified for 3^2 through 3^9')


if __name__ == '__main__':
    main()
