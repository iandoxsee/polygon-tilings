"""Projected collision counts for odd squarefree two-orbit conductors."""
from math import gcd
from sympy import factorint

def test(n,g,k):
    fac=factorint(n)
    assert n%2 and len(fac)>1 and all(t==1 for t in fac.values())
    assert gcd(n,g*k)==1
    def fold(a,b=n):return min(a%b,-a%b)
    U=[j for j in range(1,n//2+1) if gcd(j,n)==1]
    H=sorted({fold(pow(g,j,n)) for j in range(len(U))})
    assert len(H)%2 and fold(k) not in H
    total=shared=0
    print('N',n,'H generator',g,'k',fold(k))
    for p in fac:
        m=n//p
        powers={fold(pow(p,i,m),m) for i in range(len(U))}
        D={i for i in U if fold(i,m) in powers}
        T={fold(i,m) for i in H}
        S={fold(k*i,m) for i in H}
        assert S==T or not (S&T)
        A=[i for i in H if fold(i,m)==fold(k,m)]
        a=len(U)//len(D)
        b=len(U)//len({fold(i*j) for i in H for j in D})
        assert (a==b)==(set(H)<=D)
        r=a-b
        total+=2*r
        shared+=r if A else 0
        print(' p',p,'places',a,'fiber',len(H)//len(T),
              'match',A[0] if A else '-','bits',2*r,'->',r if A else 0)
    print(' total',total,'->',shared)
    return total,shared

if __name__=='__main__':
    assert __debug__
    assert test(679,326,62)==(4,2)
    assert test(903,64,2)==(12,6)
    assert test(903,64,209)==(12,0)
    assert test(903,79,130)==(8,4)
    assert test(903,209,130)==(8,0)
