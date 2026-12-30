"""Two explicit examples of simultaneous local squares. Python 3.9+ and SymPy."""
from math import gcd, isqrt, prod
from sympy import divisors, isprime, primefactors, primitive_root

S = (2, 3, 5, 7, 11, 13, 31)
L = 8 * prod(S[1:])
TARGETS = (31, 62, 93, 124, 186)
EXAMPLES = [(85645561, 40960920), (148959971161, 74481847440)]


def traces(n, r):
    """Reduce the primitive traces at a prime congruent to 1 or -1 mod 4n."""
    assert (r - 1) % (2*n) == 0 or (r + 1) % (2*n) == 0
    if (r - 1) % (2*n) == 0:
        a = pow(int(primitive_root(r)), (r - 1)//n, r)
        x = (a + pow(a, -1, r)) % r
    else:
        # r = -1 mod 4. The element (t+i)/(t-i) belongs to the norm-one torus.
        assert r % 4 == 3
        def doubling(x, k):
            if k == 0:
                return 2, x
            a, b = doubling(x, k//2)
            y = (a*b - x) % r
            return (y, (b*b - 2) % r) if k % 2 else ((a*a - 2) % r, y)
        for t in range(1, 5000):
            y = (2*(t*t - 1)*pow(t*t + 1, -1, r)) % r
            x = doubling(y, (r + 1)//n)[0]
            if all(doubling(x, n//p)[0] != 2 for p in primefactors(n)):
                break
    seq = [2, x]
    for j in range(2, n+1):
        seq.append((x*seq[-1] - seq[-2]) % r)
    assert seq[n] == 2 and all(seq[n//p] != 2 for p in primefactors(n))
    return [seq[j] for j in range(1, n//2+1) if gcd(j, n) == 1]


def audit(P, A):
    Q, delta = A*A, P*P - 4*A*A
    N = max(TARGETS)
    assert delta != 0 and gcd(P,Q) == 1
    assert P % L == 1 and A % L == 0 and all(L % (2*n) == 0 for n in TARGETS)
    assert P*P not in (Q, 2*Q, 3*Q, 4*Q)
    large = [P, P+2*A, abs(P-2*A)]
    assert all(isprime(r) and r < 2**64 for r in large)
    # The first N signs of both sequences. For complex roots these force
    # theta < pi/(2N), as the first crossing would give V_j <= 0.
    U, V = [0, 1], [2, P]
    for j in range(2, N+1):
        U.append(P*U[-1] - Q*U[-2])
        V.append(P*V[-1] - Q*V[-2])
    assert all(x > 0 and x % L == 1 for x in U[1:]+V[1:])
    C = {}
    for k in range(2, N+1):
        quotient, remainder = divmod(U[k], prod(C[d] for d in divisors(k) if 1<d<k))
        assert remainder == 0
        C[k] = quotient
    for n in TARGETS:
        c = C[n]
        assert c > 0 and isqrt(c)**2 != c
        assert gcd(c, delta*prod(U[1:n])) == 1
        assert c % L == 1
        for r in large:
            factors = [(P*P - Q*(2+y)) % r for y in traces(n, r)]
            assert all(pow(v, (r-1)//2, r) == 1 for v in factors)
            assert prod(factors) % r == c % r
        # Every divisor of A sees each factor as P^2. Two is covered by L.
        assert gcd(c, P*Q*delta) == 1
    print(P, A, 'real' if delta>0 else 'complex', len(TARGETS), 'verified')


if __name__ == '__main__':
    for pair in EXAMPLES:
        audit(*pair)



def audit_fixed(M):
    assert M % 6 == 0
    P, Q = 98*M*M - 1, 64*M*M
    delta = P*P - 4*Q
    assert gcd(P, Q) == 1 and P > Q+1
    for r in primefactors(P*delta):
        assert pow(2, (r-1)//2, r) == 1
    v = P
    for a in range(2, 11):
        k = 2**(a-2)
        c = v*v - 2*Q**k
        assert (v-1)**2 < c < v*v
        if a >= 3:
            assert c % 8 == 1
            for r in primefactors(P*Q*delta):
                if r != 2:
                    assert pow(c, (r-1)//2, r) == 1
        v = c


if __name__ == '__main__':
    for M in (6, 30, 42, 66, 210):
        audit_fixed(M)
    print("Fixed example checks through 1024 passed")
