"""Small checks for rank-cover.md. Pure Python 3, assertions enabled."""
from math import isqrt


def runs(q,jumps):
    assert len(jumps)%2==0
    f=[]
    bit=0
    for i in range(q):
        if i in jumps:
            bit ^= 1
        f.append(bit)
    return f


def check(q):
    assert all(q%k for k in range(2,isqrt(q)+1))
    B = isqrt(q)//8
    cases = [[0,q//2], [0,2*B], [0,2*B,2*B+1,2*B+4],
             [0,2*B,2*B+3,2*B+5,q//2,q//2+7]]
    for jumps in cases:
        f=runs(q,jumps)
        support=set()
        total=0
        for i in range(B+1,2*B+1):
            positions={y for y in range(q) if f[(i*y)%q]!=f[(i*y+i)%q]}
            assert i<=len(positions)<=len(jumps)*i
            support.update(positions)
            total+=len(positions)
        print("q B changes covered total",q,B,len(jumps),len(support),total)
    for e in {0,1,2*B,q//2,q//3,q//7,q//11,q//13,(q*71)//189}:
        points={}
        for i in range(B+1,2*B+1):
            u=pow(i,-1,q)
            for w in range(-2*B,2*B+1):
                points.setdefault(u*(w+e)%q,[]).append((i,w))
        for t in range(2,B+1):
            count=sum(len(ps)>=t for ps in points.values())
            assert count*(t-1)**2<=9*B**2
            assert t*sum(len(ps) for ps in points.values() if len(ps)>t)<=27*B**2
        for x,ps in points.items():
            if len(ps)<2:
                continue
            i,w=ps[0]
            j,z=ps[1]
            assert all((j-i)*(v-w)==(z-w)*(k-i) for k,v in ps)
    print("Multiplicity and collinearity checks passed for",q)


if __name__=="__main__":
    for q in (1009,10007,65537):
        check(q)
