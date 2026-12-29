"""Exact integer checks of the tests in return-digits.md. Requires SymPy."""
from math import prod
from functools import lru_cache
from sympy import divisors, factorint, primerange


@lru_cache(None)
def div(n):
    return tuple(divisors(n))


def dense(n):
    answer = 1
    for p, a in sorted(factorint(n).items()):
        if p > 4*answer:
            break
        answer *= p**a
    t = div(answer)
    assert all(y <= 4*x for x, y in zip(t, t[1:]))
    return answer


def samples(H):
    return [s for s in div(H//prod(factorint(H))) if H//s > 2]


def slopes(q, H, mode):
    # mode 0 old slopes, 1 also p +/- 1, 2 all allowed samples
    D = set()
    for s in ([1] if mode < 2 else samples(H)):
        h = H//s
        for w in [-1, 1]:
            D.update(s*d for d in div((q+w)//2) if 2*d % h)
            if mode:
                for p in factorint(H):
                    if p > 2:
                        D.update(s*d for d in div((p+w)//2))
    return D


def reach(D):
    assert 1 in D
    L = 1
    for d in sorted(D):
        if d > 3*L:
            break
        L = d
    return L


def dist(a, m):
    return min(a % m, (-a) % m)


def possible(q, R, D, B, L, interior=False):
    # max |x_(i+1)| = 1/c as a strict upper bound
    c = 4*L if interior else 2
    E = [v for v in range(0, (R+1)//2, 2*B)
         if all(2*(v % (2*d)) < d for d in div(R))]
    residues = {(v+w) % (2*R) for v in E for w0 in E for w in (w0, -w0)}
    for j in range(2*B, q//(4*L)+2, 2*B):
        if 4*L*c*j >= c*q+4*L:
            break
        if j % (2*R) not in residues and (-j) % (2*R) not in residues:
            continue
        if all(4*c*dist(d*j, q) < c*q+4*d for d in D):
            return True
    return False


def screens(q,H):
    R = (q+1)//(2*H)
    B = dense(R)
    D = [slopes(q,H,m) for m in range(3)]
    a,b,L = map(reach,D)
    old = B == R and (8*B-2)*a >= q
    gap = (8*B-2)*a >= q
    prime = (8*B-2)*b >= q
    sample = (8*B-2)*L >= q
    scale = any((8*dense(s*R)-2)*L >= q*s for s in samples(H))
    full = scale or not possible(q,R,D[2],B,L)
    interior = full or not possible(q,R,D[2],B,L,True)
    return [old,gap,prime,sample,scale,full,interior]


def angles():
    # y = absolute angle divided by pi. Work in units of 1/N.
    N = 509
    count = 0
    for R in range(1,201):
        B = dense(R)
        for a in range(1,(N+1)//2):
            if not all(0 < 2*((r*a) % (2*N)) < N for r in div(R)):
                continue
            v,x = divmod(R*a,N)
            assert v % (2*B) == 0 and 0 < 2*x < N
            assert all(2*(v % (2*d)) < d for d in div(R))
            assert 2*v < R
            count += 1
    return count


def extra_primes():
    # Evaluate C by recurrence modulo odd primes at the extra slopes,
    # independently of the polynomial quotient calculation.
    count = 0
    for q in primerange(7,301):
        if q % 8 != 7:
            continue
        for H in div((q+1)//2):
            if H < 3:
                continue
            D = slopes(q,H,2)
            P,Q = 1,2
            n = H*q
            u = [0,1]
            for j in range(2,n+1):
                u.append(P*u[-1]-Q*u[-2])
            C = {}
            for j in div(n):
                if j == 1:
                    continue
                previous = prod(C[d] for d in div(j) if 1 < d < j)
                assert u[j] % previous == 0
                C[j] = u[j]//previous
            for ell in primerange(3,201):
                if ell == q:
                    continue
                if not any(u[2*d] % ell == 0 for d in D):
                    continue
                assert pow(C[n],(ell-1)//2,ell) == 1
                count += 1
    return count


if __name__ == "__main__":
    assert screens(167,12)[:2] == [False,True]
    assert screens(887,111)[1:3] == [False,True]
    print("angle tests", angles())
    print("residue tests", extra_primes())
    pairs = [screens(q,H) for q in primerange(23,10_000) if q % 24 == 23
             for H in div((q+1)//2) if H > 2]
    tally = [sum(col) for col in zip(*pairs)]
    print(len(pairs),tally)
    assert len(pairs)==3163 and tally==[2345,2725,2862,2920,2925,3021,3049]
