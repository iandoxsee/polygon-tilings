"""Check the four comparable-coefficient ranges using only the recurrence."""
from collections import Counter
from math import gcd, isqrt

def is_prime(n):
    return n > 1 and all(n%i for i in range(2, isqrt(n)+1))

def atom(n, P, Q, primes):
    """Möbius inversion over actual divisors, with no root calculations."""
    u, v, num, den = 0, 1, 1, 1
    for j in range(1,n+1):
        u, v = v, P*v - Q*u
        if n%j == 0:
            if sum((n//j)%p == 0 for p in primes)%2:
                den *= u
            else:
                num *= u
    quotient, remainder = divmod(num,den)
    assert remainder == 0
    return quotient

counts = Counter()
for n in range(31,121):
    if any(n%(i*i)==0 for i in range(2,isqrt(n)+1)):
        continue
    primes = [p for p in range(2,n+1) if n%p==0 and is_prime(p)]
    d = sum(gcd(j,n)==1 for j in range(1,n))//2
    k = d//2
    for c,s in enumerate([3,4,6,1], start=1):
        if c in (2,3) and d%2:
            continue
        a = n//s if n%s==0 and is_prime(n//s) else 1
        for sign in (-1,1):
            # E/a a signed unit, or a signed unit adjusted modulo c.
            shift = next(j for j in range(1,c+1) if (a*sign*j-1)%c==0)
            E = sign*a*shift
            threshold = (1<<(5*d+5)) * (9*a*n*n)**d * shift**(k+1)
            P = (threshold if d%2 else isqrt(threshold)) + 1
            while P%c != 1%c or gcd(P,E)>1:
                P += 1
            Q, rem = divmod(P*P-E,c)
            assert rem == 0 and gcd(P,Q)==1 and Q>1
            A = atom(n,P,Q,primes)
            # The integer gap excludes this square even without a rank check.
            assert isqrt(a*abs(A))**2 != a*abs(A)
            if a>1:
                assert A%a==0 and A%(a*a)!=0
                if c==4:
                    assert (P*P-4*Q)%a==0
                else:
                    u,v = 0,1
                    for j in range(1,s+1):
                        u,v = v,(P*v-Q*u)%a
                        assert (u==0) == (j==s)
            counts[(c, 'ordinary' if a==1 else 'corrected')] += 1
print(dict(sorted(counts.items())))
print('Total checks', sum(counts.values()))

large = 0
for n in range(31,72):
    if n%3==0 or any(n%(i*i)==0 for i in range(2,isqrt(n)+1)):
        continue
    primes = [p for p in range(2,n+1) if n%p==0 and is_prime(p)]
    d = sum(gcd(j,n)==1 for j in range(1,n))//2
    k = d//2
    H = (1<<(5*d+4))*(9*n*n)**d
    h = 3
    while h<=H or h**(2*k+2-d)<=(1<<(d+2))*H:
        h *= 3
    P = isqrt(3*h//2)
    if P%3==0:
        P += 1
    Q = P*P+h
    assert P*P>H and P*P//2 <= h <= 3*P*P//4
    assert h**(2*k+2)>4*H*max(P*P,h)**d
    A = atom(n,P,Q,primes)
    assert isqrt(abs(A))**2!=abs(A)
    large += 1
print('Large prime power checks', large)
