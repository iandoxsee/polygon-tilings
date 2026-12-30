"""Exact checks of the repeated-prime grid formulas. Python 3.9+, no packages."""
from functools import lru_cache
from math import gcd, isqrt


def factors(n):
    return [r for r in range(2, n+1) if n % r == 0 and
            all(r % t for t in range(2, isqrt(r)+1))]


def W(n, x):
    return min(x % n, (-x) % n) & 1


def direct_digit(n, a):
    """D as a sum over literal divisors, without squarefree simplifications."""
    total = 0
    for h in range(2, n+1):
        if n % h or gcd(h, a) != 1:
            continue
        d = n//h
        if all(d % (r*r) != 0 for r in range(2, isqrt(d)+1)):
            total ^= W(h, pow(a, -1, h))
    return total


def digit(m, p, q, b, a, c):
    """Alternative D calculation, reducing inverse search to at most aq labels."""
    n = m*p**b
    total = 0
    for d in range(1, m+1):
        if m % d:
            continue
        h = n//d
        # If q divides d the shift is zero modulo h. Otherwise B=a+cdH.
        r, shift = (1, 0) if d % q == 0 else (q, c*d)
        H = h//r
        assert H >= 3
        matches = []
        for k in range(-(a*r//2), (a*r+1)//2):
            x, rem = divmod(1+k*H, a)
            if rem == 0 and (k+shift*x) % r == 0:
                matches.append(x)
        B = a+c*(n//q)
        assert len(matches) == (gcd(B, h) == 1)
        if matches:
            x, = matches
            assert 2*abs(x) < h and (B*x-1) % h == 0
            total ^= x & 1
    return total


@lru_cache(None)
def unit_prefix(m, q, residue):
    cumulative = [0]
    for j in range(1, m+1):
        contributes = gcd(j, m) == 1 and (residue == 0 or j % q == residue)
        cumulative.append(cumulative[-1] + int(contributes))
    assert cumulative[-1] % 2 == 0
    return cumulative


def crossings(m, p, q, b, t, a, c):
    """Count exactly over the stated intervals, taking parity only at the end."""
    n = m*p**b
    top = t*n//(2*p)
    total = 0
    den = pow(2*c, -1, q)
    for i in range(1, (a*q*t+p-1)//p, 2):
        low = i*n//(2*a*q)
        assert i*p < a*q*t
        counts = unit_prefix(m, q, (-i*den) % q)
        total += (top//m-low//m)*counts[-1] + counts[top % m] - counts[low % m]
    return total & 1


def audit(m, p, b, max_a, seen, summary):
    q = max(factors(m))
    n = m*p**b
    assert m % p == 0 and b >= 1 and q % 2 and m % 2
    assert all(m % (r*r) for r in factors(m)) and m > q
    rows = [j for j in range(1, n//2+1) if gcd(j, n) == 1]
    cutoffs = [t*n//(2*p) for t in range(1, p)]

    @lru_cache(None)
    def literal(u):
        # Prefixes of the original masks, without using the switch formula.
        masks = []
        pos = bit = 0
        for K in cutoffs:
            while pos < len(rows) and rows[pos] <= K:
                bit ^= W(n, u*rows[pos])
                pos += 1
            masks.append(bit)
        return direct_digit(n, u), masks

    for a in range(1, min(max_a+1, n//q)):
        D0, F0 = literal(a)
        assert D0 == digit(m, p, q, b, a, 0)
        for c in range(1, q):
            D1, F1 = literal(a+c*(n//q))
            assert D1 == digit(m, p, q, b, a, c)
            summary['digit'] += 1
            vals = [D0 ^ D1]
            for t, (x, y) in enumerate(zip(F0, F1), 1):
                expected = crossings(m, p, q, b, t, a, c)
                assert x ^ y == expected, (m,p,q,b,t,a,c,x,y,expected)
                vals.append(x ^ y)
                summary['mask'] += 1
            key = (m,p,a,c,pow(p,b,2*a*q))
            if key in seen:
                assert seen[key] == vals
                summary['repeat'] += len(vals)
            seen[key] = vals


def main():
    if not __debug__:
        raise RuntimeError("Leave assertions enabled")
    seen = {}
    summary = dict(mask=0, digit=0, repeat=0)
    for m in (15, 21, 33, 35, 39, 55, 65, 77, 105, 165, 195, 231):
        for p in factors(m):
            for b in range(1, 10):
                n = m*p**b
                if n > 7000:
                    break
                audit(m, p, b, n if n <= 350 else 12, seen, summary)
    assert summary['repeat'] > 0
    print(summary)


if __name__ == "__main__":
    main()
