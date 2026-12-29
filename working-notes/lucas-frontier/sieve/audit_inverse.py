"""Independent small-parameter checks of the inverse-label formulas.
No arithmetic or asymptotic conclusion is established by this audit.
"""
from math import gcd
from random import Random


def toggles(values):
    out = set()
    for v in values:
        out.symmetric_difference_update((v,))
    return out


def polynomial_mod(P, Q):
    while P and P.bit_length() >= Q.bit_length():
        P ^= Q << (P.bit_length() - Q.bit_length())
    return P


def polynomial_gcd(P, Q):
    while Q:
        P, Q = Q, polynomial_mod(P, Q)
    return P


def polynomial(E):
    a = min(E, default=0)
    return sum(1 << (e-a) for e in E)


def random_checks():
    rng = Random(1940)
    entries = poles = repeated = overlapping = shared_prime = 0
    for trial in range(160):
        q = rng.choice((43, 67, 101, 149))
        j = rng.choice((2, 2, 3)) if q==43 else 2
        a = rng.choice([a for a in (3, 5, 6, 7, 10, 11) if a*a <= q+1])
        M, m = q**(j-1), q**j
        # Build B from positive positions, directly taking opposite classes.
        K = rng.randrange(a*M, a*m//2)
        B = toggles(z % m for z in range(1, K+1) if gcd(z, a)==1 and z%q)
        d = rng.randrange(1, 11)
        b = (2*d*K+m)//(2*m)
        A = a*d
        for u, v in ((1, 1), (2, 3), (3, 5), (5, 7), (7, 3)):
            n = u*v
            E = set()
            for t in range(q):
                y = ((1+t*M)*pow(v, -1, m)*pow(u, -1, m)) % m
                if (y in B) != (m-y in B):
                    E.add(t*d % q)

            def exps(start, stop):
                z0 = start + (pow(n, -1, M)-start) % M
                return {d*((n*z-1)//M) for z in range(z0, stop, M) if gcd(a,z)==1}

            F = exps(-K,K+1)
            assert E == toggles(e%q for e in F)
            left = exps(-K,-K+a*M)
            right = exps(K+1,K+1+a*M)
            assert F ^ {f+A*n for f in F} == left ^ right
            top = {e+b*n*q for e in left} ^ {e-b*n*q for e in right}
            assert toggles(e%q for e in top) == E ^ {(e+A*n)%q for e in E}
            entries += 1
            if A <= 2*b or b==0 or n%2==0 or u==1:
                continue
            D = A*n
            for w in (u,v):
                # u,v are distinct odd primes here.
                assert (D//(D & -D)) % w == 0
            # Determine pole orders directly from gcd of polynomials by
            # removing every root of smaller order from X^D+1.
            part = (1 << D) | 1
            for p in range(3, D+1, 2):
                if D%p==0 and all(p%k for k in range(2, int(p**0.5)+1)):
                    smaller = (1 << (D//p)) | 1
                    divisor = polynomial_gcd(part, smaller)
                    quotient = 0
                    while part:
                        shift = part.bit_length()-divisor.bit_length()
                        assert shift>=0
                        quotient ^= 1<<shift
                        part ^= divisor << shift
                    part = quotient
            order = D & -D
            g = polynomial_gcd(part, polynomial(top))
            assert 2*(g.bit_length()-1) <= part.bit_length()-1
            assert (g!=1) == ((2*b) % (A//order)==0)
            poles += 1
            repeated += order>1
            overlapping += g!=1
            shared_prime += gcd(n,A)>1

    print("frequency entries and compressed numerators checked:", entries)
    print("primitive-root pole tests:", poles)
    print("including even A, positive cancellation, labels dividing A:",
          repeated, overlapping, shared_prime)


if __name__ == "__main__":
    random_checks()
