"""Check dyadic separation with direct signed multiplications (Python 3, SymPy)."""
from sympy import primerange
from math import gcd

def lowbit(n):
    return n & -n

def rows(n):
    h=n//2
    out={}
    for a in [1<<i for i in range(n.bit_length()+1)]:
        r=pow(a,-1,n)
        t=[0]
        for j in range(1,h+1):
            x=r*j%n
            t.append(t[-1]^int(n<3*x<2*n))
        out[a]=t
    return out

def check(n):
    tab=rows(n)
    h,s=n//2,n//3
    for k in range(1,s+1):
        d=lowbit(k if k%2==0 else k+1)
        assert tab[1][k]==0 and tab[d][k]==1
    for k in range(s,h):
        L=h-k
        b=2*lowbit(L)
        assert tab[b][h]^tab[b][k]!=(L%2)
    for v in tab.values():
        assert v[h]==tab[1][h]
    assert not any(len({v[k] for v in tab.values()})==1 for k in range(1,h))
    return h-1

if __name__=='__main__':
    assert __debug__
    alln=[n for n in range(5,1600) if gcd(n,6)==1]
    print('Moduli, proper prefixes:',len(alln),sum(map(check,alln)))
    pairs=0
    for n in primerange(5,500):
        tab=rows(n)
        for a in range(n//3):
            for b in range(a+1,n//3+1):
                d=lowbit(b-a if (b-a)%2==0 else a+b+1)
                assert tab[d][a]!=tab[d][b]
                pairs+=1
    print('Lower pairs:',pairs)
