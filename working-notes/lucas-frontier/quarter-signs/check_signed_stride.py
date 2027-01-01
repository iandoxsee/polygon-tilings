"""Signed strides. Run with Python 3.10+ and the sibling census directory."""
from collections import defaultdict
from math import gcd, isqrt
from pathlib import Path
import sys

from check_transfer import terms, witness
from scaling_census import square, stage

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'census'))
import census

B = census.B


def direct(p, q):
    """Return the first applicable stage. Inputs are eligible real pairs."""
    if q % 2 == 0:
        return 0 if q % 16 or (square(q) and isqrt(q) % 16) else 99
    s = stage(p, q)
    if s == 99 and p % 4 == 2 and q < 0 and q % 4 == 3:
        return 7
    return s


def ordinary():
    via = {}
    for q in range(-isqrt(B), isqrt(B)+1):
        for p in range(1, B+1):
            if not q or gcd(p, q) > 1 or p*p <= 4*q:
                continue
            s = direct(p, q)
            u, v, w = 2, p, q
            while v <= B and abs(w) <= B:
                u, v, w = v, p*v-q*u, w*q
                if v <= B and abs(w) <= B:
                    via[v, w] = min(s, via.get((v, w), 99))
    assert {k for k in via if via[k] == 0} == set(census.samples())
    return via


def forward(via, level):
    gain = defaultdict(set)
    for a in range(2, B+1):
        for t in range(1, min(a-1, B//a)+1):
            if gcd(a, t) > 1:
                continue
            for b in (t, -t):
                if direct(a+b, a*b) > level:
                    continue
                d = 1
                while (a*t)**d <= B:
                    p, q = a**d - b**d, -(a*b)**d
                    if p <= B and min(direct(p, q), via.get((p, q), 99)) > level:
                        gain[p, q].add((a, b, d))
                    d += 1
    return gain


def reverse(via):
    # Reconstruct powers from the target discriminant, by exact lookups.
    levels = (0, 2, 7)
    gains = {l: defaultdict(set) for l in levels}
    counts = dict.fromkeys(levels, 0)
    roots = {}
    for d in range(1, B.bit_length()):
        roots[d] = defaultdict(list)
        for z in range(-B, B+1):
            if z and abs(z)**d <= B:
                roots[d][z**d].append(z)
    eligible = 0
    for p in range(1, B+1):
        for q in census.axis:
            tag = census.rule(p, q)
            if tag in 'ZGD':
                continue
            eligible += 2
            if tag == 'C':
                continue
            s = direct(p, q)
            assert (s == 0) == (tag not in 'XY')
            old = min(s, via.get((p, q), 99))
            for l in levels:
                if old <= l:
                    counts[l] += 2
            delta = p*p-4*q
            if old == 0 or not square(delta):
                continue
            x, y = (p+isqrt(delta))//2, (isqrt(delta)-p)//2
            assert x-y == p and -x*y == q
            for d, lookup in roots.items():
                for a in lookup.get(x, ()):
                    if a <= 0:
                        continue
                    for b in lookup.get(y, ()):
                        assert a > abs(b) and gcd(a, b) == 1
                        src = direct(a+b, a*b)
                        for l in levels:
                            if src <= l < old:
                                gains[l][p, q].add((a, b, d))
    print('Eligible signed pairs', eligible)
    assert eligible == 2433528 and counts == {0:1499778, 2:1507678, 7:1992288}
    for l in levels:
        assert gains[l] == forward(via, l)
        extra = 2*len(gains[l])
        print('Stage', l, 'old', counts[l], 'gain', extra, 'total', counts[l]+extra)
    return gains[2]


def tau(n):
    return 2*n if n % 2 else n//2 if n % 4 == 2 else n


def tails(gains):
    # Pick positive roots with d >= 2. Use the smallest available stride
    # with v_2(ab) in {2,3} or ab = 3.
    print('|P| Q a b d source_cutoff target_cutoff')
    for (p, q), choices in sorted(gains.items()):
        d, a, b = min((d, a, b) for a, b, d in choices
                      if d >= 2 and b > 0 and (a*b == 3 or a*b % 16 in (4, 8, 12)))
        N = 13 if a*b == 3 else census.depth(a+b, a*b, False)[1]
        assert 3 <= N <= 31
        # For n >= 31, d*tau(n) >= n >= N. Check all earlier indices,
        # then continue through 120 for a regression test.
        u = terms(p, q, 120)
        bad = [n for n in range(2, 121) if not witness(p, q, u, n)]
        assert bad == ([2] if p in (8, 9) else [])
        print(p, q, a, b, d, N, 3 if bad else 2)


def audit():
    # Directly inspect first occurrences and exact exponents via recurrence.
    # Test both signs of b, even and odd d, and the three index classes.
    checks = 0
    for a in range(2, 10):
        for b in range(1-a, a):
            if gcd(a, b) != 1:
                continue
            for d in range(1, 7):
                p, q = a**d-b**d, -(a*b)**d
                u = terms(a+b, a*b, d*120)
                v = terms(p, q, 60)
                for r in range(3, 400, 2):
                    if any(r % t == 0 for t in range(2, isqrt(r)+1)):
                        continue
                    if (a-b) % r == 0:
                        continue
                    k = next((i for i in range(1, len(u)) if u[i] % r == 0), 0)
                    if not k or k % d:
                        continue
                    n = tau(k//d)
                    if not 2 <= n <= 60:
                        continue
                    assert tau(n)*d == k and (p*p-4*q) % r
                    assert next(i for i in range(1, len(v)) if v[i] % r == 0) == n
                    w, z = u[k], v[n]
                    while w % r == 0:
                        assert z % r == 0
                        w, z = w//r, z//r
                    assert z % r
                    checks += 1
    print('Prime/rank/valuation checks', checks)


def uniform():
    count = 0
    for a in range(2, 101):
        for b in range(1-a, a):
            if gcd(a, b) != 1 or a*b % 4 != 2:
                continue
            for d in (4, 5, 6):
                p = a**d-b**d
                if d == 4:
                    f = a*a+b*b
                    assert f % 8 == 5
                if d == 5:
                    f = p//(a-b)
                    assert f % 8 in (3, 7)
                if d == 6:
                    f = max((a*a+a*b+b*b, a*a-a*b+b*b), key=lambda z: z % 8)
                    assert f % 8 == 7
                assert p % f == 0 and d % gcd(f, p//f) == 0
                assert not square(p)
                count += 1
                if a <= 15:
                    q = -(a*b)**d
                    u = terms(p, q, 42)
                    assert all(witness(p, q, u, n) for n in range(2, 43))
    assert 74**3-47**3 == 549**2
    print('Uniform theorem, boundary stride checks', count)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    g = reverse(ordinary())
    assert len(g) == 13
    tails(g)
    audit()
    uniform()
