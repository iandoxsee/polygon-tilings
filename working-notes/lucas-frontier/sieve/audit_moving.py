"""Binary sign tests and an independent full rank comparison."""
from collections import Counter
from math import gcd
from sympy import n_order, primerange, factorint

def insert(v, rows, extend=False):
    while v:
        k = v.bit_length()
        if k not in rows:
            if extend:
                rows[k] = v
            return False
        v ^= rows[k]
    return True

def data(m):
    # Odd subgroup and representatives of the 2-group up to sign.
    A, T = set(), []
    for j in range(1, m):
        if gcd(j, m) == 1:
            x = pow(j, 1 << m.bit_length(), m)
            A.add(x)
            if x == 1 and 2*j < m:
                T.append(j)
    A = sorted(A)
    ix = {x:i for i,x in enumerate(A)}
    f = {x:sum((t*x % m) % 2 for t in T) % 2 for x in A}
    rows = {}
    for x in A:
        v = sum(f[x*y % m] << i for i,y in enumerate(A))
        insert(v, rows, True)
    return A, ix, rows

def check(m, depth=2):
    order = int(n_order(2,m))
    q = order // (order & -order)
    if q == 1:
        return ()
    A, ix, rows = data(m)
    starts = [pow(2, order//p, m) for p in factorint(q)]
    def diff(x):
        return 1 ^ (1 << ix[x])
    for x in starts:
        if insert(diff(x), rows):
            return (x,)
    if depth > 1:
        for x in starts:
            for y in A[1:]:
                v = diff(x) ^ diff(y) ^ diff(x*y % m)
                if v and insert(v, rows):
                    return (x,y)
    return ()

def full(m, steps):
    # Direct rank of projected signs on the full real group.
    U = [j for j in range(1, m//2+1) if gcd(m,j) == 1]
    def fold(j):
        return min(j % m, -j % m)
    def shift(f,x):
        return {j:f[fold(x*j)] for j in U}
    def delta(f,x):
        return {j:f[j]^v for j,v in shift(f,x).items()}
    def rank(f):
        rows = {}
        for x in U:
            insert(sum(v<<i for i,v in enumerate(shift(f,x).values())),rows,True)
        return len(rows)
    aim = {j:int(j==1) for j in U}
    x = steps[0]
    s = x if x%2 else x+m
    signs = {j:(s*j//m)%2 for j in U}
    for z in steps:
        aim = delta(aim,z)
        signs = delta(signs,z)
    return rank(aim),rank(signs)

if __name__ == '__main__':
    assert __debug__
    cnt = Counter()
    winners = []
    for p in primerange(3,71):
        for q in primerange(p+1, 5000//p+1):
            m = int(p*q)
            steps = check(m)
            cnt[len(steps)] += 1
            if len(steps)==2:
                winners.append((m, steps))
            if m <= 500:
                if steps:
                    a,b = full(m, steps)
                    assert a == b > 0
                order = int(n_order(2,m))
                for r in factorint(order):
                    if r == 2:
                        continue
                    x = pow(2,order//r,m)
                    a,b = full(m,(x,))
                    A,ix,rows = data(m)
                    assert (a==b)==insert(1^(1<<ix[x]),rows)
    print('Products of two distinct odd primes up to 5000')
    print('One shift, additional two shifts, inconclusive:',cnt[1],cnt[2],cnt[0])
    print('Smallest two-shift examples:', sorted(winners)[:8])
    print('Independent full sign checks through 500 passed.')
