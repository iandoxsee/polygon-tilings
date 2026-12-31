"""Binary trace and interval diagnostics. Python 3.10+, SymPy."""
from math import gcd, prod
from sympy import factorint, divisors, mobius

def test(n, inertia=True):
    fac = factorint(n)
    q = max(fac)
    m = n // q**fac[q]
    d = prod(p for p in fac if fac[p] > 1)
    step = n//d
    def fold(a):
        return min(a%n, -a%n)
    g = [a for a in range(1,n//2+1) if gcd(a,n)==1]
    pos = {a:i for i,a in enumerate(g)}
    # Ramanujan sums from the divisor formula, independent of local filters.
    c = {a:sum(r*int(mobius(n//r)) for r in divisors(a))%2 for a in divisors(n)}
    R = [a for a in g if c[gcd(n,1-a)]^c[gcd(n,1+a)]]
    E = 0
    for a in R:
        E ^= 1<<pos[fold(a*a)]
    # On each fiber E sums translations with step index coprime to d.
    shifts = [k*step for k in range(d) if gcd(k,d)==1]
    def row(a):
        z = 0
        for k in shifts:
            z ^= 1<<pos[fold(a+k)]
        return z
    assert E == row(1)
    if len(g)>300:
        return 0
    J = [a for a in g if not inertia or a%m in (1%m,(-1)%m)]
    reps = {}
    for a in g:
        if a not in reps:
            for h in J:
                reps[fold(a*h*h)] = a
    # Equality of projected values on every orbit is a binary linear test.
    eq = [row(a)^row(reps[a]) for a in g]
    # Bits encode the result of all tests on the current prefix.
    partial = 0
    seen = {0}
    for i in range(len(g)-1):
        partial ^= sum(((r>>i)&1)<<j for j,r in enumerate(eq))
        assert partial not in seen,(n,i)
        seen.add(partial)
    assert all(r.bit_count()%2==0 for r in eq)
    return len(g)*(len(g)-1)//2

if __name__ == '__main__':
    total = cases = 0
    for n in range(13,601,2):
        f = factorint(n)
        q = max(f)
        m = n//q**f[q]
        d = prod(p for p in f if f[p]>=2)
        if m<=q+1 and (q*q<=n and f[q]>=2 or q-1>8*d):
            total += test(n)
            cases += 1
        elif d>1 or q>=11:
            total += test(n, False)
            cases += 1
    for n in (3**2*5**2*7**2, 3**2*5**2*229, 5**2*7**2*11**2):
        test(n)
    print(cases, 'small levels,',total,'pairs of prefixes, plus 3 large trace tests')

