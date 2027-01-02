"""Compare direct Jacobi reference and unramified trace formulas."""
from math import gcd
from sympy import divisors, mobius, jacobi_symbol

def cyclo(n):
    num = den = 1
    for d in divisors(n):
        z = abs(1-(-2)**d)
        mu = mobius(n//d)
        if mu == 1:
            num *= z
        elif mu == -1:
            den *= z
    assert num%den == 0
    return num//den

def audit(n):
    m = n//gcd(n,2)
    A = cyclo(n)
    bits = [0]
    for i in range(1,m):
        # Ramanujan trace parity at an odd conductor
        bits.append(bits[-1] ^ (gcd(i,m)==m//rad(m)))
    parity = lambda t: bits[t%m]
    for r in range(1,2*n,2):
        if gcd(r,n)!=1:
            continue
        z = (pow(-2,(1-r)//2,A)*((1+2**r)//3))%A
        j = int(jacobi_symbol(z,A))
        u = pow(r,-1,m)
        e = parity(2)^parity(2*u)
        if n%2==0:
            e ^= parity(1)^parity(u)^((r//2)&1)*(rad(m)==m)
        assert j==(-1)**e, (n,r,j,e)
        yield j

if __name__ == '__main__':
    from sympy import factorint
    from functools import lru_cache
    from math import prod
    @lru_cache(None)
    def rad(n):
        return prod(factorint(n))
    a = [j for n in range(31,401) if n%4!=0 for j in audit(n)]
    print(len(a), 'trace/Jacobi comparisons,', a.count(-1), 'negative')
