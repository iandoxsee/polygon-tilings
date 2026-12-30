"""Independent residue and angle tests for four-q.md. Python 3 + SymPy."""
from math import prod
from sympy import primerange, nextprime, primitive_root, divisors, mobius

def fold(j,m):
    return min(j%m,-j%m)

count=orbits=0
for q in primerange(7,180):
    if q%4!=3: continue
    N=4*q
    l=int(nextprime(N))
    while (l-1)%N:l=int(nextprime(l))
    g=pow(int(primitive_root(l)),(l-1)//N,l)
    for j in range(1,q//2+1):
        i=j if j%2 else j+q
        h=j*pow(2,-1,q)%q
        a,b=i,i+2*q
        lhs=int(3*fold(a,N)>N)^int(3*fold(b,N)>N)
        assert lhs==int(fold(h,q)*6>q)
        assert lhs==(int(3*fold(h,q)>q)^int(3*fold(2*h,q)>q))
        for x in range(1,30):
            for ref in (3,6):
                if q==67: continue
                y=fold(2*x,67)
                lhs=sum(int(67*fold(c,N)<N*x)^int(ref*fold(c,N)<N) for c in [a,b])%2
                rhs=int(134*fold(h,q)<q*(67-2*y))^int(6*fold(h,q)<q)
                assert lhs==rhs,(q,j,x,ref)
                count+=1
        for k in [1,3,5,15,35]:
            if k%q==0: continue
            E=[(int(e),int(mobius(k//e))) for e in divisors(k)]
            def phi(t,X):
                return prod(pow((1-pow(g,t*e,l)*pow(X,e,l))%l,mu,l) for e,mu in E)%l
            def F(t,X):return phi(t,X)*phi(-t,X)%l
            for X in (1,-1,2,3):
                if any(pow(pow(g,t,l)*X,e,l)==1 for e,_ in E
                       for t in (a,-a,b,-b)): continue
                assert F(a,X)*F(b,X)%l==F(4*h,-X*X)
                orbits+=1
print('norm signs and paired polynomial tests:', count,orbits)
