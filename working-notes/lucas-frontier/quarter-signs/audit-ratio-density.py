"""Count vanishing at infinity using direct products and shifted colors."""
from math import isqrt

def scan(p,all_ratios):
    assert p>30 and all(p%i for i in range(2,isqrt(p)+1))
    t=[0]*p
    r=0
    for i in range(1,p):
        if t[i]:continue
        j=i
        while not t[j]:
            t[j]=t[p-j]=1<<r
            j=2*j%p
        r+=1
    d=p//2
    f=d//r
    def prod(a,b):
        return t[(a+b)%p]^t[(a-b)%p]
    def v(a):
        return prod(1,a)^prod(2,a)
    def label(x):
        return min(x%p,-x%p)
    for j in (range(2,f-1) if all_ratios else [2]):
        l=pow(2,j,p)
        b=pow(l,-1,p)
        skip={1,2,label(b),label(2*b)}
        assert len(skip)==4
        z=both=total=0
        for c in range(1,d+1):
            if c in skip:continue
            e=c*l%p
            assert len({1,2,c,label(e)})==4
            total+=1
            A=v(c)^v(e)
            B=prod(c,1)^prod(c,e)^prod(2,1)^prod(2,e)
            X=prod(c,1)^prod(c,2*b)
            Y=prod(c,2)^prod(c,b)
            W=prod(1,2)^prod(c,e)
            assert A==X^Y and B==X^W
            z+=A==0
            both+=A==B==0
        assert total==d-4 and 2*z<=7*(2*f-1)
        yield p,r,f,l,total,z,both

if __name__=='__main__':
    if not __debug__:raise SystemExit("Enable assertions")
    rows=[row for p in range(31,750,2) if all(p%i for i in range(2,isqrt(p)+1))
          for row in scan(p,True)]
    print("All ratios for primes 31..749 including r=1 for identity checks")
    print("families",len(rows),"quartets",sum(row[4] for row in rows))
    print("p r f ratio candidates first_zero both_zero")
    for p in (41,137,521,953,1601,1889,2297,65537):
        print(*next(scan(p,False)))
