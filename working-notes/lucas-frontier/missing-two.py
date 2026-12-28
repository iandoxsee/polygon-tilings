"""Exact sign, step-function and recurrence checks for missing-two.md."""
from math import gcd, isqrt, prod
from collections import Counter
from sympy import factorint, kronecker_symbol, divisors

stats = Counter()
for m in [15,21,33,35,39,55,65,77,105,165,195,231,385]:
    for D in divisors(m):
        if D % 4 != 3:
            continue
        L = 4*m
        js = [j for j in range(1,2*m,2) if gcd(j,m)==1]
        neg = [j for j in js if kronecker_symbol(4*D,j)==-1]
        for x in [1,3,5,7,9,11,13,m,3*m]:
            for u in range(1,91,2):
                if gcd(u,L)!=1 or kronecker_symbol(4*D,u)!=1:
                    continue
                def bit(j, x=x, N=L):
                    return j*x*u//N - j*x//N
                assert sum(bit(j) for j in neg)%2 == 0
                stats['character'] += 1
                for i in range(1,m//2+1):
                    if gcd(i,m)>1:
                        continue
                    j = i if i%2 else i+m
                    rhs = bit(i,x,m)+bit(i,x*pow(2,-1,m),m)
                    assert (bit(j)+bit(j+2*m)-rhs)%2 == 0, (m,D,x,u,i)
                    stats['fibers'] += 1

for r in range(5,2000):
    if len(factorint(r))!=1 or prod(factorint(r))!=r:
        continue
    changes = [i for i in range(3*r) if i%3==1 and i*(i+1)%r==0]
    y = 3*((r-1)//3)
    assert len(changes)==2 and y<=changes[0]<2*y<=changes[1]
    stats['isolated jumps'] += 1

for D in range(3,100,4):
    if prod(factorint(D))!=D:
        continue
    for h in (1,3,5):
        Q = h*h*D
        for P in range(4,161,4):
            if gcd(P,Q)>1 or P*P<=4*Q:
                continue
            U = [0,1]
            for n in range(2,601):
                U.append(P*U[-1]-Q*U[-2])
                if n%2==0 or n%D:
                    continue
                a = U[n]
                for old in [P*P-4*Q]+[U[n//p] for p in factorint(n)]:
                    while (g:=gcd(a,old))>1:
                        a //= g
                assert isqrt(a)**2 != a
                stats['prime power' if len(factorint(n))==1 else 'composite radical'] += 1
for p in range(7,260,4):
    if len(factorint(p))!=1 or prod(factorint(p))!=p:
        continue
    neg = [j for j in range(1,2*p,2) if kronecker_symbol(4*p,j)==-1]
    for x in range(1,30,2):
        if x%p==0:
            continue
        for u in range(1,120,2):
            if kronecker_symbol(4*p,u)!=1:
                continue
            C = sum(j*x*u//(4*p)-j*x//(4*p) for j in neg)%2
            assert C==(x*u//4-x//4)%2==int(u%8 in (5,7))
            stats['prime correction'] += 1
    def F(x):
        x += (1-x%2)*p
        return sum(x*i//p for i in range(p//4+1,p//2+1))%2
    assert any((F(2*x)+F(x)+F(2))%2 for x in range(1,p))
    stats['prime periods excluded'] += 1
print(dict(stats))
