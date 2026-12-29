"""Cross-check reduced test bits with exact integer symbols and direct floors.
Python 3.10+ and SymPy. Run alongside multiples.py with assertions on.
"""
from fractions import Fraction
from math import gcd
from sympy import jacobi_symbol, cyclotomic_poly
from multiples import CASES, tests, cells, make_test


def check(m,H):
    count = 0
    for p in (29,31,37,41,43,47,53,59,61,67,71,73):
        if p <= 2*H:
            continue
        n = m*p
        R = int(cyclotomic_poly(n, 2))
        N = n//2
        for h in range(2,H+1):
            for a,b in tests(m,h):
                r = a*pow(b,-1,n)%n
                if r%2 == 0:
                    r += n
                if n%2 == 0:
                    r = a*pow(b,-1,2*n)%(2*n)
                # Direct reduction of the sine quotient at the reference prime.
                unit = pow(2,(1-r)//2,R) * (2**r-1) % R
                want = int(jacobi_symbol(unit,R) == -1)
                masks = [0]
                for j in range(1,N+1):
                    masks.append(masks[-1] ^ (j*r//n % 2 if gcd(j,n)==1 else 0))
                for left,right in cells(m,H):
                    lo,hi = -(-left*n//1), -(-right*n//1)
                    residue,f = make_test(m,a,b,left)
                    assert residue == r%(2*m)
                    for k in range(lo,hi):
                        assert want^masks[k] == f(p,k), (m,p,k,a,b)
                        count+=1
    print(m, count)


if __name__ == "__main__":
    for m,h in CASES:
        check(m,h)
