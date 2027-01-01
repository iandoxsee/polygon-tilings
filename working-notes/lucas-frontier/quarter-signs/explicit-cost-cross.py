"""Independent cross-check of the two largest boxes via homogeneous layers."""
from math import gcd,isqrt

def layer(x,base,c):
    q=base
    y=1
    for a in c:
        y=y*x+a*q
        q*=base
    return abs(y)
for n,pm,qm,c,bad in [(36,131,4260,[-12,54,-112,105,-36,3],6),
                      (42,183,8423,[-11,44,-78,60,-16,1],42)]:
    count=0
    for p in range(1,pm+1):
        x=p*p
        for base in range(-qm,qm+1):
            if not base or gcd(p,base)!=1 or (base==1 and p<=2):continue
            y=layer(x,base,c)
            if y==0: raise AssertionError((n,p,base))
            while (d:=gcd(y,bad))>1:y//=d
            if isqrt(y)**2==y:raise AssertionError((n,p,base))
            count+=1
    print('Layer check',n,count,'pairs, no square after removing index primes')
