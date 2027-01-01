"""Single doubling orbit. Standard Python, run with assertions enabled."""
from functools import cache
from itertools import combinations, product
from math import isqrt


def check(p):
    assert p % 48 == 17 and all(p % k for k in range(2, isqrt(p)+1))
    d = p//2
    mask = (1 << p)-1
    one = mask ^ 1  # zero constant representative mod Phi_p

    def mul(x, y):
        z = 0
        while y:
            i = (y & -y).bit_length()-1
            y &= y-1
            z ^= (x << i & mask) ^ (x >> (p-i))
        return z ^ (mask if z & 1 else 0)

    def eta(i):
        return (1 << (i % p)) ^ (1 << (-i % p))

    @cache
    def s(i):
        return sum(1 << (j*i % p) for j in range(1, p, 2))

    piv = {}
    for x in [one] + [s(i)^s(1) for i in range(1, d+1)]:
        while x:
            k = x.bit_length()
            if k not in piv:
                piv[k] = x
                break
            x ^= piv[k]

    D, i = [], 1
    while i not in D:
        D.append(i)
        i = min(2*i % p, -2*i % p)
    f = len(D)
    assert 2*f == d and 3 not in D and pow(2, f, p) == p-1
    u = sum(eta(i) for i in D)
    assert mul(u,u) == u
    # Coordinates in the two complementary idempotents.
    def tr(x):
        return ((x & u).bit_count()//2 % 2) + 2*((x & (one^u)).bit_count()//2 % 2)

    @cache
    def inv(i):
        z = s(i)^s(2*i)
        assert mul(z,eta(i)) == one
        return z

    @cache
    def edge(i,j):
        v = mul(inv((i+j)*pow(2,-1,p)), inv((i-j)*pow(2,-1,p)))
        assert mul(v,eta(i)^eta(j)) == one
        return tr(mul(eta(i),v))

    def run(center):
        @cache
        def a(i):
            if center is None:
                return eta(i)
            if center % 2 == 0:
                return inv(i)
            z = s(i)^s(3*i)
            assert mul(z,one^eta(i)) == one
            return z

        # Denominator bits are constant on D and cancel.
        t = tr(a(1))
        assert t == 3 if center in (2,-2) else t in (1,2)
        odd = [tr(mul(a(1),a(D[k]))) for k in range(1,f//2,2)]
        total = 0
        for v in odd:
            total ^= v
        assert total & t == t
        if f % 8 == 0:
            assert len(set(odd)) > 1

        @cache
        def b(i,j):
            return tr(mul(a(i),a(j)))

        for w in combinations(D,4):
            i,j,k,l = w
            def match(h):
                return (h(i,k)^h(j,l), h(i,l)^h(j,k), h(i,j)^h(k,l))
            r,t,s0 = match(edge)
            x,y,z = match(b)
            def act(bit, dx, dy):
                return (((r^t)*dx ^ r*dy) & bit, (r*dx ^ (r^s0)*dy) & bit)
            images = set()
            for dx,dy in product(range(2), repeat=2):
                a1,a2 = act(1,dx,dy)
                b1,b2 = act(2,dx,dy)
                images.add((b1//2+2*a1,b2//2+2*a2))
            if len(images)==4 and (x^y,x^z) not in images:
                return w
        return None

    ws = [run(c) for c in (None, -1, 1, 2, -2)]
    print(p, f, len(piv), d, *ws, flush=True)
    if f % 8 == 0:
        assert all(ws)


if __name__ == '__main__':
    assert __debug__
    print('p f rank d infty -1 1 2 -2')
    for p in [17,401,449,929,977,1361,1409,1697]:
        check(p)
