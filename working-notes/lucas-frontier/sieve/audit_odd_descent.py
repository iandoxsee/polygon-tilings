"""Test the identities before assuming any missing witness."""
from random import Random
from sympy import primerange
def mag(x,d):
    return min(x%d,-x%d)
rng=Random(91)
trials=folds=hits=0
for p in primerange(17,170):
    for _ in range(50):
        N=rng.randrange(3,min(14,p//2))
        Y=rng.randrange(1,p,2)
        Z=rng.randrange(1,p,2)
        def F(a,b):
            return sum(mag((b-a*y)*pow(p,-1,2*b),2*b)*p<=b*Z for y in range(1,Y+1,2))
        for b in range(1,N+1):
            for u in range(1,2*b,2):
                a=mag(b-p*u,2*b)
                assert (a+b)%2==1
                assert F(a,b)==sum(mag(u*y,2*b)*p<=b*Z for y in range(1,Y+1,2))
                trials+=1
            for a in range(b+1,N+1,2):
                assert F(a,b)==F(abs(a-2*b),b)
                folds+=1
            if mag(b*Z-p,2*p)<=N*Y:continue
            for a in range(1+b%2,N+1,2):
                t=a*pow(b,-1,p)%p
                if t%2==0:t+=p
                assert F(a,b)==sum(mag(y*t,2*p)<=Z for y in range(1,Y+1,2))
                hits+=1
print('Numerator choices, folds, stable counts:',trials,folds,hits)
assert min(trials,folds,hits)>1000
