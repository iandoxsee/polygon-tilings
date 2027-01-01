"""Cross-check the short cofactor test directly by integer recurrence."""
from collections import Counter
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError('Assertions must be enabled')


def prime(l):
    return l >= 2 and all(l % d for d in range(2, isqrt(l)+1))


def seq(P, Q, n):
    u = [0, 1]
    while len(u) <= n:
        u.append(P*u[-1] - Q*u[-2])
    return u


def face(u, m, a):
    ds = [j for j in range(1, m+1) if m % j == 0]
    assert all(u[a*j] % u[j] == 0 for j in ds)
    return prod(u[a*j]//u[j] for j in ds)


def witness(u, delta, n):
    a = abs(u[n])
    assert a
    for old in [delta] + u[1:n]:
        while (g := gcd(a, old)) > 1:
            a //= g
    return isqrt(a)**2 != a


def main():
    ps = [l for l in range(2, 220) if prime(l)]
    stats = Counter()
    for P in range(-4, 5):
        for Q in range(-10, 11):
            if not P*Q or gcd(P,Q)>1 or P*P in (Q,2*Q,3*Q,4*Q):
                continue
            u = seq(P,Q,600)
            for l in ps:
                m = next((j for j in range(3,40) if u[j] % l == 0), None)
                if not m or P % l == 0 or any(m % (j*j) == 0 for j in range(2,7)):
                    continue
                assert u[m+1] % l
                for p in ps:
                    if m*p > 600:
                        break
                    if p < 5 or m % p == 0:
                        continue
                    k, r = divmod(p,2*m)
                    y, small = face(u,m,p), face(u,m,r)
                    sigma = sum(j for j in range(1,m+1) if m % j == 0)
                    unit = pow(u[m+1],k*sigma,l)
                    assert (r*y-p*small*unit**2)%l == 0
                    stats['transport'] += 1
                    if l > 2 and p % m in (1,m-1):
                        eps = 1 if p % m == 1 else -1
                        assert pow(y,(l-1)//2,l) == pow(eps*p,(l-1)//2,l)
                        stats['signed reductions'] += 1
                    if k:
                        stats['nonzero shifts'] += 1
                    if (r*p)%l == 0:
                        stats['singular checks'] += 1
                    if p*m <= 12 or any(m % j == 0 and j+1 >= p for j in ps):
                        continue
                    if u[m] % p == 0 and m <= p+1:
                        continue
                    assert y % 3 == 1
                    if pow(r*p*small,(l-1)//2,l) == l-1 and l > 2:
                        assert witness(u,P*P-4*Q,m*p)
                        stats['witness confirmations'] += 1
                        if y > 0 and y % 24 == 1:
                            stats['positive and 1 mod 24'] += 1
    print(dict(stats))
    P,Q,m,p,l = 1,5,77,13,15557396009
    assert prime(l)
    u = seq(P,Q,m*p)
    assert u[m] % l == 0 and all(a % l for a in u[1:m])
    y = face(u,m,p)
    assert y > 0 and y % 24 == 1
    assert pow(y,(l-1)//2,l) == l-1 and witness(u,-19,m*p)
    print('At 1001, rank',m,'prime',l,'face residue',y % l,'Euler residue',l-1)


if __name__ == '__main__':
    main()

