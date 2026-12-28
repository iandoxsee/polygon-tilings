"""Independent finite certificate for Pell square-class rank. Python 3.10+."""
if not __debug__:
    raise RuntimeError("Enable assertions")
from math import isqrt,prod
from sys import argv

def rank_test(N):
    assert N>=30 and __debug__
    # Any genuine square relation is annihilated by every row retained below.
    pell=[0,1]
    for i in range(2,31):
        pell.append(pell[-2]+2*pell[-1])
    special=[2,3,5,6,10,15,30]
    assert pell[1]==1 and pell[7]==13**2
    x=prod(pell[i] for i in special)
    assert isqrt(x)**2==x and isqrt(x)==1006379706500
    rel=sum(1<<(i-1) for i in special)
    pivots={}
    p=2*N+1
    tried=used=0
    while len(pivots)<N-3 and p<100*N:
        p+=2
        if any(p%i==0 for i in range(3,isqrt(p)+1,2)):
            continue
        tried+=1
        residues=bytearray(p)
        for k in range(1,p//2+1):residues[k*k%p]=1
        a,b=0,1
        row=0
        for j in range(N):
            if not b:break
            if not residues[b]:row|=1<<j
            a,b=b,(a+2*b)%p
        else:
            used+=1
            assert (row & 65)==0 and (row&rel).bit_count()%2==0
            while row:
                i=row.bit_length()
                if i not in pivots:
                    pivots[i]=row
                    break
                row^=pivots[i]
    # Highest-index pivots leave the smallest index in each disjoint relation free.
    assert set(range(1,N+1))-pivots.keys()=={1,2,7}
    print('First',N,'terms. Rank',len(pivots),'of',used,'nonzero-support rows from',tried,'primes. Last prime',p)
if __name__=='__main__':
    rank_test(int(argv[1]) if len(argv)>1 else 2048)
