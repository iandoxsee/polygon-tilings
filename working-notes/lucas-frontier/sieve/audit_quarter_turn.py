"""Illustrate Sections 2–4 of quarter-turn.md. Python 3 and SymPy."""
from sympy import primerange, sqrt_mod


def check(q):
    i = int(sqrt_mod(-1, q))
    h = (q-1)//2

    def reduced(x):
        return min(x % q, -x % q)

    def words(p):
        # Symmetric difference between an interval and its rotation.
        z = 0
        for j in range(1, h):
            z ^= (1 << reduced(j*p)) ^ (1 << reduced(j*p*i))
            yield z

    base = {}
    for k, v in enumerate(words(1), 1):
        base.setdefault(v, []).append(k)
    assert 0 not in base
    hits = set()
    for p in range(2, h+1):
        if p == reduced(i):
            continue
        for L, v in enumerate(words(p), 1):
            if v in base:
                hits.update((p, L, D) for D in base[v])
    expected = {(reduced(r*t), L, D)
                for r in (1, i) for t, L, D in [(2, h-1, 1), (h, 1, h-1)]}
    assert hits == expected, (q, hits, expected)
    return len(hits)


if __name__ == "__main__":
    assert __debug__
    counts = [check(q) for q in primerange(61, 1200) if q % 4 == 1]
    print(len(counts), "small primes checked,", sum(counts), "matches")
