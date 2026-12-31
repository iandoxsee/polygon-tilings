"""Check the additional sign and floor calculations at cutoff 8D."""
from sympy import kronecker_symbol, factorint
from math import gcd
total = 0
for m in range(3, 52, 2):
    p = max(factorint(m))
    prime_power = len(factorint(m)) == 1
    if prime_power and p%4 == 1:
        continue
    for b in [4,5,6]:
        M = 2**b*m
        sig = [j for j in range(1,M//2,2) if gcd(m,j)==1]
        for D in range(1,m+1,2):
            if m%D or (prime_power and D != p) or any(v>1 for v in factorint(D).values()):
                continue
            for disc in [D if D%4==1 else 4*D,8*D]:
                neg = [j for j in sig if kronecker_symbol(disc,j)==-1]
                for t in [1,3]:
                    u = 1+4*m*t
                    if prime_power and disc==8*D and p%8!=7:
                        continue
                    for y in range(1,min(M//2,8*m),2):
                        sign = sum((j*y*u)//M-(j*y)//M for j in neg)%2
                        assert sign == int(prime_power), (m,b,D,disc,y)
                        total += 1
print(total)
