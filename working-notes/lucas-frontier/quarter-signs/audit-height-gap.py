"""Independent integer checks of both large-coefficient ranges."""
from math import gcd, isqrt

def atom(n, P, Q):
    u, v = 0, 1
    top, bottom = 1, 1
    for j in range(1, n+1):
        u, v = v, P*v-Q*u
        if n % j == 0:
            if sum((n//j)%p == 0 for p in primes) % 2:
                bottom *= u
            else:
                top *= u
    a, r = divmod(top, bottom)
    assert not r
    return a

def check(n, P, Q):
    a = atom(n, P, Q)
    assert a > 0 and isqrt(a)**2 != a

first = second = 0
for n in range(31, 151):
    if any(n%(p*p) == 0 for p in range(2, isqrt(n)+1)):
        continue
    primes = [p for p in range(2,n+1) if n%p == 0 and
              all(p%j for j in range(2,isqrt(p)+1))]
    d = sum(gcd(i,n)==1 for i in range(1,n))//2
    k = d//2
    for Q in (-8, -1, 1, 5):
        bound = (1 << (7*d+5))*abs(Q)**(k+1)
        P = (bound if d%2 else isqrt(bound))+1
        while gcd(P,Q)>1:
            P += 1
        check(n,P,Q)
        first += 1
    if d%2 or (n%2 == 0 and len(primes)==2):
        continue
    for P in (1, 2, 5):
        Q = (1 << (5*d+5))*n**(2*d)*P**(2*k+2)+1
        check(n,P,Q)
        check(n,P,-Q)
        second += 2
print(f'Checks passed. First range {first}, second range {second}.')
