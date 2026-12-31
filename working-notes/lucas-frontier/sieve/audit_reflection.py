"""Finite independent tests for local-reflection.md, standard Python."""
from math import gcd
from itertools import combinations_with_replacement


def v2(n):
    return (n & -n).bit_length()-1


def val(t, k):
    x, a = t%k, 1
    while x != 1:
        x = x*t % k
        a += 1
    return v2(a)


def factors(k):
    f = []
    for p in range(3, k+1, 2):
        if k%p == 0:
            f.append(p)
            k //= p
            if k%p == 0:
                return []
    return f


def test(k, p, primes):
    r = k//p
    b = v2(p-1)
    g = next(x for x in range(1, k, r)
             if x%p and pow(x, 2**(b-1), p) == p-1)
    s = pow(g, 2**(b-1), k)
    js = [j for j in range(k//4+1, k//2+1) if gcd(k,j)==1]
    def word(u):
        u += k*(u%2==0)
        return [sum(2*x*j*u//k-2*x*j//k for j in js)%2 for x in range(k)]
    assert any(word(s)), (k, p)
    base = word(g)
    ts = [2] + [t for t in range(3, 32, 2) if gcd(t,k)==1]
    costs = {t:2**(b-max(0, val(t,p)-val(t,r))) for t in ts}
    passes = common = 0
    for a in (1,2,3):
        for row in combinations_with_replacement(ts,a):
            if 1+sum(costs[t] for t in row) > 2**(b-1):
                continue
            vec = base
            for t in row:
                vec = [u ^ vec[t*i%k] for i,u in enumerate(vec)]
            assert any(vec), (k, p, row)
            passes += 1
            common += 2 in row and len(set(row))==len(row) and a>1
    return passes, common


if __name__ == '__main__':
    splits = checks = common = 0
    for k in range(15, 406, 2):
        primes = factors(k)
        if len(primes)>1:
            for p in primes:
                a,b = test(k,p,primes)
                splits += 1
                checks += a
                common += b
    print(splits, "splits,",checks,"lists,",common,"with 2 and distinct odd multipliers")
