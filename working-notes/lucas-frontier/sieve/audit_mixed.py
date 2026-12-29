"""Independent numerical inputs for mixed_digits.py. Python 3.10+ and SymPy."""
from math import gcd
from sympy import jacobi_symbol, primerange
from mixed_digits import TESTS, reduced


def check_levels(p,c,a):
    """Use the cyclotomic norm identity and all the original unit floors."""
    N = 3**c*p**a
    D = N//p
    R = (2**N-1)*(2**(D//3)-1)//((2**D-1)*(2**(N//3)-1))
    first = None
    count = 0
    for l in range(2,2*p,2):
        r = 1+l*D
        val = int(jacobi_symbol(pow(2,(1-r)//2,R)*(pow(2,r,R)-1),R)==-1)
        raw,model = [],[]
        for k in range(N//2+1):
            if gcd(k,N)==1:
                val ^= (r*k//N)%2
            raw.append(val)
            b,d = k%(3*p),k//D
            bit = int(2*(l%p)>p)^int(2*(3*l%p)>p)
            bit ^= sum((l*j+d)//p for j in range(1,b+1) if j%3)%2
            model.append(bit)
        if first is None:
            first,base = raw,model
        else:
            for k in range(len(raw)):
                assert raw[k]^first[k]==model[k]^base[k],(N,l,k)
                count += 1
    return count


def check_fractions(p):
    count = ties = 0
    for a,v in TESTS:
        l = a*pow(v,-1,p)%p
        l += (l%2)*p
        for d in range(p//2+1):
            bit = int(2*(l%p)>p)^int(2*(3*l%p)>p)
            for b in range(3*p//2+1):
                if b%3:
                    bit ^= (l*b+d)//p%2
                I,J = (a*b+v*d)//p,v*d//p
                assert bit==reduced(a,v,I,J,p,b,d),(a,v,p,b,d)
                count += 1
                ties += int((a*b+v*d)%p==0 or v*d%p==0)
    return count,ties


if __name__ == "__main__":
    print("raw differences",sum(check_levels(*args) for args in
          [(11,1,2),(11,2,2),(11,3,2),(11,1,3),(17,1,2),(31,1,2)]))
    totals = [check_fractions(p) for p in primerange(31,140)]
    print("fraction checks",sum(n for n,t in totals),"ties",sum(t for n,t in totals))
    primes = list(primerange(5,500))
    for p in primes:
        h = (p-1)//2
        for l in range(2,2*p,2):
            target = int(2*(l%p)>p)^int(2*(2*l%p)>p)
            bit = sum((l*j+h)//p for j in range(1,p-3,2))%2
            assert bit^target == (h*(h+1)//2)%2
    print("S=2 obstruction checked at",len(primes),"primes")
