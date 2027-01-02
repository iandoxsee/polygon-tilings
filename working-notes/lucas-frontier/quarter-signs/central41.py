"""Commutators, signs and two independent auxiliary-prime computations."""
from math import gcd
from runpy import run_path
from pathlib import Path
from sympy import isprime

def cross(a,b):
    # basis dual to the characters 21,5,17, in order 12,13,23
    u,v,w=a
    x,y,z=b
    return ((u*y+v*x)%2,(u*z+w*x)%2,(v*z+w*y)%2)

def main():
    n=1785
    fac=[3,5,7,17]
    inertia=[(1,0,0),(0,1,0),(1,0,0),(0,0,1)]
    rows=[]
    for p,t in zip(fac,inertia):
        def bit(q):
            return int(q!=p and pow(p,q//2,q)==q-1)
        f=(bit(3)^bit(7),bit(5),bit(17))
        rows.append(cross(t,f))
    print('Commutator constraints',rows)
    possible=[(x,y,z) for x in range(2) for y in range(2) for z in range(2)
              if all((x*i+y*j+z*k)%2==0 for i,j,k in rows)]
    assert possible==[(0,0,0),(1,1,0)]
    U=[i for i in range(1,n//2+1) if gcd(i,n)==1]
    fold=lambda x:min(x%n,-x%n)
    for b in (0,sum(3*i<n for i in U),sum(6*i<n for i in U)):
        for a in range(len(U)+1):
            v=set(U[min(a,b):max(a,b)])
            assert {fold(256*i) for i in v}!=v or len(v) in (0,len(U))
    l=42841
    assert isprime(l) and l%(8*n)==1
    assert 19**2-21==4*85
    for a in (10180,-10180):
        assert (a*a-21)%l==0
        assert pow((19+a)*pow(2,-1,l),l//2,l)==l-1
    print('Signs, norm and two residue tests passed at',l)
    here=Path(__file__).resolve().parent
    run_path(str(here/'inertia-primes.py'))['screen'](n,3,l,gen=256)
    run_path(str(here/'audit-inertia-fields.py'))['check'](n,3,2,256,[l])
    print('Both split-prime tests passed')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Leave assertions on')
    main()
