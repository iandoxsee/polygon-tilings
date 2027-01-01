"""Independent checks on divisor products, candidates and test frequencies."""
from itertools import product
from math import gcd, isqrt, prod
from random import Random

if not __debug__:
    raise RuntimeError("Enable Python assertions")


def factors(n):
    out = []
    for p in range(2, isqrt(n)+1):
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
    return out + ([n] if n > 1 else [])


def square(x):
    return isqrt(x)**2 == x


def possible(n):
    out = []
    for p in factors(n):
        m = n
        while m % p == 0:
            m //= p
        if m <= p+1:
            out.append(p)
    return out


def run_square_checks():
    assert possible(12) == [2,3]
    for n in range(13,10001):
        assert len(possible(n)) <= 1
    eligible_above = 0
    counts = [0,0,0]
    for P,Q in product(range(-6,7), repeat=2):
        if gcd(P,Q)!=1 or not P*Q:
            continue
        u = [0,1]
        earlier = abs(P*P-4*Q)
        for n in range(2,221):
            u.append(P*u[-1]-Q*u[-2])
            a = abs(u[-1])
            if not a:
                break
            if n>12:
                # Strip all primes present at *any* earlier index or in Delta.
                residual = a // gcd(a,pow(earlier,a.bit_length(),a))
                layers = [1]
                for p in factors(n):
                    layers += [d*p for d in layers]
                value = prod(abs(u[n//d]) for d in layers)
                hit = 1 if square(value) else 2 if any(
                    square(value*r) for r in possible(n)) else 0
                assert square(residual) == bool(hit)
                counts[hit] += 1
                if n>30 and P*P not in (Q,2*Q,3*Q,4*Q):
                    assert not hit
                    eligible_above += 1
            earlier *= a
    print("Eligible cases above 30, all witnessed",eligible_above)
    print("Divisor-product cases (witness, square, twist)", counts, "total",sum(counts))


def local_checks():
    rng = Random(2027)
    for d in (5,13,17):
        # At (3,2), these are prime Mersenne terms of rank d.
        ell = 2**d-1
        assert factors(ell)==[ell]
        D = d-1
        z = next(x for x in range(2,d) if len({pow(x,j,d) for j in range(D)})==D)
        f = [int(pow(2**pow(z,j,d)-1,(ell-1)//2,ell)==ell-1) for j in range(D)]
        assert all(f[x] != f[(x+D//2)%D] for x in range(D))
        # Exponents here are shifted down by one.
        low = D*D
        for i,j in product(range(D),repeat=2):
            ones = 0
            for a,b in product(range(D),repeat=2):
                w = i*a+j*b
                ones += f[w%D]^f[(w+a)%D]^f[(w+b)%D]^f[(w+a+b)%D]
            low = min(low,ones,D*D-ones)
        assert 4*low >= D*D
        print("d, minimum count of either sign, total pairs",d,low,D*D)
        if d==17:
            for _ in range(2000):
                x = [rng.randrange(D) for _ in range(3)]
                e = [rng.randrange(1000000) for _ in x]
                vals = []
                for b in product((0,1),repeat=3):
                    y = [a+j*k for a,j,k in zip(x,b,(2,2,4))]
                    old = sum(a*i for a,i in zip(y,e))
                    vals.append(sum(f[(old+sum(a*j for a,j in zip(y,t)))%D]
                                    for t in product((0,1),repeat=3)) % 2)
                assert sum(vals)%2==1
            print("Three-coordinate comparisons",2000)


if __name__ == "__main__":
    run_square_checks()
    local_checks()
