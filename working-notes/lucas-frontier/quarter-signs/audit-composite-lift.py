"""Exact independent arithmetic for composite-lift.md. Python 3 with SymPy."""
from itertools import product
from math import gcd, lcm, prod
from sympy import Matrix, cyclotomic_poly, factorint, primitive_root, resultant, symbols


def units(n):
    return [j for j in range(1, n) if gcd(n, j) == 1]


def v2(a):
    a = abs(int(a))
    assert a
    return (a & -a).bit_length() - 1


def matrix_value(n):
    reps = [j for j in units(n) if 2*j < n]
    d = len(reps)
    divs = [(c, n//c, pow(n//c, -1, c), len(units(c)))
            for c in range(2, n+1) if n % c == 0]
    weight = {a: sum(b*phi*(2*((a*inv) % c)-c) for c,b,inv,phi in divs)
              for a in units(n)}
    mat = Matrix([[weight[i*pow(j, -1, n) % n] for j in reps] for i in reps])
    det = abs(int(mat.det(method="domain-ge")))
    den = (4*d*n)**d
    assert 4*n*det % den == 0
    return 4*n*det//den


def character_value(n):
    x = symbols('x')
    primes = list(factorint(n))
    logs = [{pow(int(primitive_root(p)), k, p): k for k in range(p-1)}
            for p in primes]
    seen = set()
    num, den = 4*n, 1
    for a in product(*(range(p-1) for p in primes)):
        if sum(a) % 2 == 0 or a in seen:
            continue
        c = prod(p for p,b in zip(primes,a) if b)
        h = lcm(*((p-1)//gcd(b, p-1) for p,b in zip(primes,a)))
        for u in units(h):
            seen.add(tuple(b*u % (p-1) for p,b in zip(primes,a)))
        coeffs = [0]*h
        for j in units(c):
            power = sum((b*h//(p-1))*log[j%p] for p,b,log in zip(primes,a,logs) if b)
            coeffs[power % h] += j
        poly = sum(cj*x**j for j,cj in enumerate(coeffs))
        num *= abs(int(resultant(cyclotomic_poly(h,x), poly, x)))
        den *= (2*c)**len(units(h))
    assert 2*len(seen) == len(units(n)) and num % den == 0
    return num//den


def trace_power(a, k, p):
    # If a=x+x^-1 this is x^k+x^-k, also for nonsplit x.
    u, v = 2, a
    for _ in range(k):
        u, v = v, (a*v-u) % p
    return u


def audit_local():
    checked = 0
    for n in range(17, 3000, 2):
        fac = factorint(n)
        if len(fac) < 2 or max(fac.values()) > 1:
            continue
        q = max(fac)
        for p in fac:
            m = n//p
            # B=0 forces rational trace. Enumerate every rational trace
            # having a root of exact order m in the quadratic extension.
            traces = [a for a in range(p) if trace_power(a,m,p) == 2
                      and all(trace_power(a,m//l,p) != 2 for l in factorint(m))]
            if traces:
                assert p % m in (1,m-1) and q == p and q*q > n
            if set(traces) & {1,2,p-1,p-2}:
                assert m == 3
        # CRT exponents of tau*zeta_q^i. The fixed residue mod m
        # makes these a single orbit even on oriented roots.
        m = n//q
        ids = [(q + m*i) % n for i in range(1, q)]
        assert all(gcd(a,n) == 1 for a in ids)
        assert len({min(a,n-a) for a in ids}) == q-1
        assert all((a*pow(ids[0],-1,n)) % m == 1 for a in ids)
        checked += 1
    return checked


if __name__ == "__main__":
    print("odd squarefree composite conductors checked for local conditions", audit_local())
    print("N   h^-    v2(h^-)")
    for n in range(17, 166, 2):
        fac = factorint(n)
        if len(fac) < 2 or max(fac.values()) > 1:
            continue
        value = matrix_value(n)
        assert value == character_value(n)
        print(n, value, v2(value))

    # The larger example uses only the equivalent primitive character product.
    q = 719
    n = 3*q
    v = v2(character_value(n))
    t = v + 2
    u = (2*(1 + 4*(q+1))**t).bit_length()-1
    print("N, v2(h^-), 12tu, q-1:", n, v, 12*t*u, q-1)
    assert 12*t*u < q-1
