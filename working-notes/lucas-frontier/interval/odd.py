"""Power-of-three and power-of-five proofs, plus the prime deficiency test.
Run beside binary.py and cross.py using Python 3.10+ with SymPy.
"""
from sympy import primerange, primitive_root
from binary import poly_gcd
from cross import factors, witness


def signs(f, g, n, cosine):
    # Read powers mod 2f to get exact signs of sine quotients.
    out = 0
    x = 1
    for i in range(n):
        y = x*g % (2*f)
        bit = f < 4*(x % f) < 3*f if cosine else (x > f) != (y > f)
        out |= int(bit) << i
        x = y
    return out


def run():
    for p, top in [(3,10), (5,7)]:
        for a in range(1, top+1):
            f = p**a
            n = (p-1)*p**(a-1)//2
            X = signs(f, 2, n, True)
            assert poly_gcd(X, (1 << n)+1) == 1
            if a > 1:
                assert X != ((1 << n)-1)
            for r in [2, 3, 5, 7, 11, 13, 17, 19, 23]:
                if r == p or pow(r, p-1, f) == 1:
                    continue
                # This index satisfies the congruences if Q=1.
                if f*r <= 20000:
                    witness(4, 1, f*r)
        print("full rank for powers of", p, "through exponent", top)
    full = more = 0
    missing = []
    for p in primerange(5, 10001):
        n = (p-1)//2
        g = int(primitive_root(p))
        g += p if g%2 == 0 else 0
        E = signs(p, g, n, False)
        k = poly_gcd(E, (1 << n)+1).bit_length()-1
        if not k:
            full += 1
        elif 4**(k+1) < p:
            more += 1
        else:
            missing.append((p, k))
    print("primes 5 to 10000, full rank", full, "additional by small deficiency", more)
    print("inconclusive (p,k)", missing)
    trials = 0
    for p in primerange(7, 70):
        for a in (2, 3):
            f = p**a
            if f > 12000:
                continue
            for u in range(1, 12000//f+1, 2):
                if u%p == 0:
                    continue
                if any(pow(r, p-1, f)==1 for r in factors(u)):
                    continue
                witness(4, 1, f*u)
                trials += 1
    print("exploratory Q=1 tests at higher primes (no threshold assumed)", trials)


if __name__ == "__main__":
    run()
