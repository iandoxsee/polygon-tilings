"""Finite checks for self-pairing.md, Python 3. No Lucas threshold inferred."""
from itertools import product
from math import gcd,prod


def check(factors, expect=True):
    # Integer coordinates in a direct product of cyclic groups.
    group = list(product(*(range(n) for n in factors)))
    power = [n & -n for n in factors]
    odds = [n//p for n,p in zip(factors,power)]
    r = sum(p>1 for p in power)
    s = 1
    while s < 2*r:
        s *= 2
    mod = [n//gcd(n,s) for n in factors]
    assert any(all((2**j+1)%o == 0 for o in odds)
               for j in range(prod(odds)+1)) == expect
    def sub(a,b):
        return tuple((x-y)%m for x,y,m in zip(a,b,factors))
    index = {g:i for i,g in enumerate(group)}
    quot = [tuple(x%q for x,q in zip(g,mod)) for g in group]
    shifts = [[index[sub(a,b)] for b in group] for a in group]
    total = bad = 0
    # The zero vector is automatic. Translate a nonzero support to contain 0.
    for v in range(1,1<<len(group),2):
        if v.bit_count()%2:
            continue
        supp = [i for i in range(len(group)) if v>>i&1]
        corr = 0
        for a in supp:
            for b in supp:
                corr ^= 1 << shifts[a][b]
        if corr:
            continue
        total += 1
        parity = set()
        for a in supp:
            parity.symmetric_difference_update([quot[a]])
        bad += bool(parity)
    assert (bad==0) == expect
    print(factors, total, bad)


if __name__ == '__main__':
    print('factors, orthogonal patterns containing zero, nonzero projections')
    for f in [(3,), (5,), (9,), (12,), (16,), (3,3), (2,8), (4,4), (2,2,3), (2,2,2,2)]:
        check(f)
    check((7,), False)
