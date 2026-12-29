"""Finite checks of the two combinatorial reductions in supports.md."""
from itertools import combinations_with_replacement
from math import gcd, prod
from sympy import factorint, primerange

def binomial_action(g):
    # For each multiset of g shifts compose all 1+T^j on the delta at 0.
    total=0
    for steps in combinations_with_replacement(range(g),g):
        v=1
        for j in steps:
            v ^= ((v<<j)|(v>>(g-j)))&((1<<g)-1)
        assert not v
        total+=1
    return total

def rad(n):
    return prod(factorint(n))

def returns(P,Q,bound=200):
    disc=P*P-4*Q
    tested=0
    for q in primerange(5,bound+1):
        if gcd(q,P*Q*disc)!=1:continue
        x,y=0,1
        for H in range(1,q+2):
            x,y=y,(P*y-Q*x)%q
            if x==0:break
        assert x==0 and (q-1)%H*( (q+1)%H )==0
        for k in range(1,min(q,10)):
            if H%k or any(e<2 for e in factorint(H//k).values()):continue
            for a in (2,3,4):
                N=H*q**a
                R=q*rad(H//k)
                assert rad(N//k)==R and N*k>=rad(N)**2
                assert max(factorint(N))==q
                tested+=1
    return tested

if __name__=='__main__':
    print('Cyclic products checked:',sum(map(binomial_action,[2,4,8])))
    print('Return reconstructions checked:',sum(returns(P,Q) for P in range(1,9)
          for Q in range(-9,10) if Q!=0 and gcd(P,Q)==1 and P*P!=4*Q
          and not (Q>0 and P*P in (Q,2*Q,3*Q))))
