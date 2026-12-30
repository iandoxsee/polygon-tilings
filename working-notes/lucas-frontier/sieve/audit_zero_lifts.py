"""Check two wrong lifts directly, without projection formulas."""
from math import gcd
from itertools import permutations


def audit(t,r,W,report=False):
    for odd in (False,True):
        m=2 if odd else 3
        stop=W if odd else (W+1)//2
        xs=[j for j in range(1,stop) if gcd(j,W)==1 and (not odd or j%2)]
        parities=set()
        base=set()
        counts=[0]*t
        for j in xs:
            if m*j>W:
                counts[j%t]+=1
        for a in range(1 if odd else 2,2*t,2):
            if a%t==0:
                continue
            u=m+a*W
            assert gcd(u,t*W)==1 and u%2
            b=sum(a*j//t for j in xs)%2
            base.add(b)
            val=sum(u*j//(t*W) for j in xs)%2
            assert val==b^(counts[-pow(a,-1,t)%t]%2)
            parities.add(val)
        assert len(base)==1 and len(parities)==2
        if report:print("odd" if odd else "ordinary",counts[1:])


if __name__=="__main__":
    audit(11,17,187,True)
    count=0
    for t,r in permutations((7,11,13,17,19,23,29,31),2):
        if r%t not in (1,t-1):
            for W in (t*r,t*t*r,t*r*r):
                audit(t,r,W)
                count+=2
    print(count,"lift tests")


def audit_quarter(t, r, c, N):
    """Check the exact quarter descent, including nonunit lift b and the norm."""
    n = 2**c * N
    M = n // 2
    b = N // t
    s = t//3
    v = t//6
    def pair(x, m):
        return min(x % m, -x % m)
    def word(x):
        return int(pair(x,t) <= s)
    def shorter(x):
        return int(pair(x,t) <= v)
    for i in range(1, M//2, 2):
        if gcd(i,N)==1:
            assert (int(i<n//4)^int(pair(3*i,n)<n//4)) == int(6*i>M)
    Y=[0]*(t//2+1)
    for i in range(1, M//2, 2):
        if gcd(i,N)==1 and 6*i<M:
            Y[pair(i,t)] ^= 1
    assert sum(Y)%2==0
    for x in range(1,t//2+1):
        assert Y[x] == sum(word(x*pow(d,-1,t)) for d in (1,2,r,2*r))%2
        assert Y[x] == (shorter(x*pow(2,-1,t))^shorter(x*pow(2*r,-1,t)))
    for u in range(1,4*t,4):
        if u%t==0:continue
        for x in range(1,t//2+1):
            total=0
            for j in range(x,n//(2*b),t):
                if j%2:
                    total^=(u*j*b//n)%2
            for j in range(t-x,n//(2*b),t):
                if j%2:
                    total^=(u*j*b//n)%2
            assert total==((u*x//t)^(u*pair(x*pow(2,-1,t),t)//t))%2


if __name__=="__main__":
    checked=0
    for t,r in permutations((7,11,13,17,19),2):
        for c in (3,4,5,6):
            for N in (t*r,t*t*r,t*r*r):
                audit_quarter(t,r,c,N)
                checked+=1
    print(checked,"quarter tests")
