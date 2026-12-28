from math import gcd,isqrt,prod
from sympy import cyclotomic_poly,Poly,Symbol,jacobi_symbol,totient,factorint,mobius
from collections import Counter
x=Symbol('x')
counts=Counter()
for n in range(5,151):
 M=2*n
 F=factorint(M)
 R=prod(F)
 def N(u):return (int(mobius(M))**2+sum(gcd(j,M)==1 for j in range(1,(2*u*R-1)//M+1)))%2
 units=[i for i in range(1,2*M+1,8 if R==2 else 4) if gcd(i,M)==1]
 bits={k:N(pow(k,-1,M)) for k in units}
 assert len(set(bits.values()))==2
 for q,a in F.items():
    if q==2:continue
    e=M//q**a
    if (q-1)%e and (q+1)%e:continue
    assert any(i%(2*e)==j%(2*e) and bits[i]!=bits[j] for i in units for j in units)
    counts['old prime witnesses']+=1
 co=Poly(cyclotomic_poly(M,x),x)
 deg=int(totient(M))//2
 assert co.degree()==2*deg
 for s in (2,6,10,14):
    for P in range(2*s+1,2*s+14,2):
        if gcd(P,s)>1:continue
        V=[2,P]
        for _ in range(deg-1):V.append(P*V[-1]-s*s*V[-2])
        D=int(co.nth(deg)*s**deg+sum(co.nth(deg+i)*s**(deg-i)*V[i] for i in range(1,deg+1)))
        U=[0,1]
        for _ in range(n-1):U.append(P*U[-1]-s*s*U[-2])
        assert U[-1]%D==0
        assert D>1
        old=gcd(D,(P*P-4*s*s)*prod(U[1:-1]))
        assert gcd(D,R)==old
        good=D
        while (g:=gcd(good,old))>1:good//=g
        assert isqrt(good)**2!=good
        counts['integer comparisons']+=1
        t=(P*pow(s,-1,D))%D
        a,b,E=2,t,1
        for k in range(1,2*M,2):
            if k in bits:
                assert jacobi_symbol(E,D)==(-1)**bits[k],(n,P,s,k)
                counts['sign tests']+=1
            E=(E+b)%D
            a,b=b,(t*b-a)%D
print(counts)
