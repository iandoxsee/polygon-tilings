"""Finite checks for support-domino.md. Run with Python 3.10+ and SymPy."""
from argparse import ArgumentParser
from functools import cache
from itertools import combinations
from math import gcd, isqrt, prod
from sympy import Matrix, Poly, Symbol, ZZ, jacobi_symbol, primerange


def primes_of(n):
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def square(n):
    return isqrt(n)**2 == n


@cache
def pell(n):
    """Binary exponentiation of 1 + sqrt(2)."""
    x, y = 1, 0
    for bit in bin(n)[2:]:
        x, y = x*x + 2*y*y, 2*x*y
        if bit == '1':
            x, y = x + 2*y, x + y
    return y


def primitive(m):
    ps = tuple(primes_of(m))
    a, b = 1, 1
    for k in range(len(ps)+1):
        u = prod(pell(m // prod(c)) for c in combinations(ps, k))
        if k % 2:
            b *= u
        else:
            a *= u
    assert b and a % b == 0
    return a // b


def arithmetic(limit):
    """Pell terms, primitive factors and paired traces, using independent recurrences."""
    p, q = 0, 1
    traces = {x: (2, -x) for x in (2, 6)}
    # Store the product over primitive factors at proper divisors.
    lower = [1]*(limit+1)
    returns = 0
    squares = []
    for m in range(1, limit+1):
        p, q = q, p+2*q
        for x, (a, b) in traces.items():
            traces[x] = b, -x*b-a
        if m == 1 or m % 2 == 0:
            continue
        assert p == pell(m)
        assert traces[2][0] - 2 == -4
        assert traces[6][0] - 2 == -8*p*p
        L, remainder = divmod(p, lower[m])
        assert not remainder and L == primitive(m)
        for j in range(3*m, limit+1, 2*m):
            lower[j] *= L
        outside = L
        while (f := gcd(outside, m)) > 1:
            outside //= f
        if outside != L:
            returns += 1
            old = L//outside
            assert list(primes_of(old)) == [old] and m % old == 0
            H = m
            while H % old == 0:
                H //= old
            assert H > 2 and (old % H in (1, H-1))
            assert pell(H) % old == 0
            assert all(pell(H // r) % old for r in primes_of(H))
            assert not square(outside)
            r = next(r for r in range(1, 2*old, 2) if pow(r, (old-1)//2, old) == old-1)
            h = m // old
            T, rem = divmod(pell(h*r), pell(h))
            assert not rem
            assert jacobi_symbol(T, old) == -1 and jacobi_symbol(T, L) == 1
        assert square(outside) == square(L)
        if square(L):
            squares.append(m)
    assert squares == [7] and primitive(7) == 13**2
    print(f'Odd indices from 3 through {limit}: {(limit-1)//2}, '
          f'returns: {returns}, square indices: {squares}')


def lifts(ps, cap):
    """All products of powers of ps strictly below cap, each exactly once."""
    if not ps:
        yield 1
        return
    p = ps[0]
    power = 1
    while power < cap:
        for rest in lifts(ps[1:], (cap-1)//power+1):
            yield power*rest
        power *= p


def supports(cutoff):
    """Apply the proposed height bound at all odd squarefree R up to cutoff."""
    tried = {}
    bad = {2}
    for R in range(3, cutoff+1, 2):
        ps = tuple(primes_of(R))
        if prod(ps) != R:
            continue
        phi = prod(p-1 for p in ps)
        candidates = sorted(lifts(ps, 10*phi))
        assert len(set(candidates)) == len(candidates)
        assert all(t < 10*phi and prod(primes_of(t*R)) == R for t in candidates)
        tried[R] = candidates
        for t in candidates:
            if square(primitive(R*t)):
                bad.add(R)
    assert tried[3] == [1, 3, 9] and tried[5] == [1, 5, 25]
    assert tried[15] == [1, 3, 5, 9, 15, 25, 27, 45, 75]
    assert bad == {2, 7}
    print(f'Odd squarefree supports from 3 through {cutoff}: {len(tried)}, '
          f'candidate indices: {sum(map(len, tried.values()))}, '
          f'excluded divisors including 2: {sorted(bad)}')


def residue_tables():
    """Symbols of Pell terms modulo small odd primes. Verify each full period."""
    for ell in primerange(3, 1000):
        period = ell-1 if ell % 8 in (1, 7) else 2*(ell+1)
        p, q = 0, 1
        bits = []
        for _ in range(period):
            v = pow(p, (ell-1)//2, ell)
            assert v in (0, 1, ell-1)
            bits.append(v if v < 2 else -1)
            p, q = q, (2*q+p) % ell
        assert (p, q) == (0, 1)
        yield ell, period, bits


def modular_supports(cutoff):
    """Check every remaining lift without constructing its full Pell factor."""
    tables = list(residue_tables())
    count = total = max_index = max_prime = 0
    survivors = []
    for R in range(3, cutoff+1, 2):
        ps = tuple(primes_of(R))
        if prod(ps) != R:
            continue
        count += 1
        cap = 10*prod(p-1 for p in ps)
        ds = [1]
        for p in ps:
            ds += [p*d for d in ds]
        assert ds[-1] == R and len(ds) == 2**len(ps)
        for t in lifts(ps, cap):
            total += 1
            m = R*t
            max_index = max(max_index, m)
            for ell, period, bits in tables:
                sign = bits[m % period]
                if not sign:
                    continue
                for d in ds[:-1]:
                    sign *= bits[d*t % period]
                    if not sign:
                        break
                if sign == -1:
                    max_prime = max(max_prime, ell)
                    break
            else:
                survivors.append(m)
    assert survivors == [7] and primitive(7) == 13**2
    print(f'Modular audit through support {cutoff}: {count} supports, {total} indices, '
          f'maximum index {max_index}, largest certificate prime {max_prime}, '
          f'surviving indices {survivors}')


@cache
def outgoing(width, occupied):
    """Complete this column with vertical dominoes or start horizontal ones."""
    full = (1 << width)-1
    def fill(mask, carry):
        if mask == full:
            yield carry
            return
        bit = (full ^ mask) & -(full ^ mask)
        yield from fill(mask | bit, carry | bit)
        if (bit << 1) <= full and not mask & (bit << 1):
            yield from fill(mask | bit | (bit << 1), carry)
    return tuple(fill(occupied, 0))


def denominator(n):
    """Recover the degree-M denominator from 2M exact rectangle counts."""
    width = n-1
    M = 2**((width+1)//2)
    row = {0: 1}
    terms = []
    for _ in range(2*M):
        terms.append(row.get(0, 0))
        nxt = {}
        for mask, count in row.items():
            for carry in outgoing(width, mask):
                nxt[carry] = nxt.get(carry, 0) + count
        row = nxt
    # A singular system would indicate that this method cannot identify Q.
    matrix = Matrix(M, M, lambda i, j: terms[M+i-j-1])
    coeff = matrix.inv(method='DM') * Matrix([-x for x in terms[M:]])
    assert all(c.is_Integer for c in coeff) and coeff[-1] != 0
    return Poly.from_list(list(reversed(coeff))+[1], Symbol('z'), domain=ZZ)


def tilings():
    out = {}
    for n in (2, 3, 5, 7, 9, 11, 13):
        q = denominator(n)
        factors = q.factor_list()[1]
        out[n-1] = sorted(g.degree() for g, e in factors for _ in range(e))
        assert (len(out[n-1]) == 1) == (n not in (2, 7))
    assert out[1] == [1, 1] and out[6] == [1, 1, 3, 3]
    print('Irreducible factor degrees by width:', out)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--million', action='store_true', help='extend support cutoff to 1000000')
    args = parser.parse_args()
    assert __debug__
    arithmetic(5001)
    supports(100)
    modular_supports(1_000_000 if args.million else 100_000)
    tilings()
