"""Exact integer checks for radical-recursion.md; Python standard library."""
from itertools import combinations, product
from math import comb, prod
from random import Random


def check_formulas():
    rng = Random(413)
    tests = 0
    for m in range(4, 25):
        for _ in range(20):
            r = [1 + (1 << (m-1))*x for x in rng.sample(range(-100, 100), 4)]
            s, p, q, e = [sum(map(prod, combinations(r, n))) for n in range(1, 5)]
            assert s % 8 == 4 and (s+q) % 16 == 8
            edges = [x+y for x,y in combinations(r, 2)]
            assert prod(edges) == s*p*q-s*s*e-q*q
            T = []
            for face in combinations(r, 3):
                T.append(prod((x+y)//2 for x,y in combinations(face, 2)))
                assert T[-1] % 8 == 1
                i = next(x for x in r if x not in face)
                assert (s*i*i+q)*8*T[-1] == prod(edges)
            assert prod(T) == prod(x//2 for x in edges)**2
            tests += 1
    print("Endpoint identity and precision tests", tests)


def periods(n):
    # In each four-point sphere take the four half-turn lifts to C
    # with doubled translations (0,0),(1,0),(1,1),(0,1).
    Q = list(combinations(range(n), 4))
    A = [(0,0), (1,0), (1,1), (0,1)]
    for i,j in combinations(range(n), 2):
        # Sample every possible conjugating word, retaining its parities.
        for signs in product((1,-1), repeat=n-2):
            c = iter(signs)
            u = [1 if l in (i,j) else next(c) for l in range(n)]
            v = []
            for q in Q:
                if i not in q or j not in q:
                    v.extend((0,0))
                else:
                    k = prod(u[l] for l in q)
                    v.extend(k*(x-y) for x,y in zip(A[q.index(i)], A[q.index(j)]))
            yield bytes(x % 8 for x in v)


def ranks(n):
    # Eliminate odd pivots over the local ring mod 8. Even residual
    # vectors are divided by 2 in the next pass. Cumulative counts give
    # the dimensions of the kernels of reduction at successive powers.
    rows = set(periods(n))
    ranks = []
    for mod in (8,4,2):
        count = 0
        while rows:
            pair = next(((i,w) for w in rows for i,x in enumerate(w) if x%2), None)
            if pair is None:
                break
            count += 1
            i, w = pair
            inv = pow(w[i], -1, mod)
            rows = {bytes((x-v[i]*inv*y) % mod for x,y in zip(v,w)) if v[i] else v
                    for v in rows}
        rows = {bytes(x//2 for x in v) for v in rows}
        ranks.append(count + (ranks[-1] if ranks else 0))
    assert ranks == [comb(n,2)-n, 2*comb(n,3)-comb(n,2), 2*comb(n,4)]
    print(n, *ranks)


if __name__ == "__main__":
    assert __debug__
    check_formulas()
    print("labels rank2 rank3 rank4")
    for n in range(4,10):
        ranks(n)
