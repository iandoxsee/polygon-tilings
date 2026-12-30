"""Direct checks for inertia-overlap.md. Python 3.10+, assertions enabled."""
from math import gcd

def rep(x,m):
    return min(x%m,(-x)%m)

def pairs(m):
    return [x for x in range(1,m//2+1) if gcd(x,m)==1]

def overlap(S,u,m):
    return sum(rep(u*x,m) in S for x in S)

def check(M,q):
    m=M*q
    G=pairs(m)
    V=pairs(M)
    fibers={v:[x for x in G if rep(x,M)==v] for v in V}
    assert all(len(c)==q-1 for c in fibers.values())
    total=0
    for K in range(1,m//2):
        A={x for x in G if x<=K}
        T={m-2*x for x in G if x>K}
        Y={v for v in V if len(A.intersection(fibers[v]))%2}
        for v in V:
            assert overlap(Y,v,M)%2 == sum(overlap(A,x,m) for x in fibers[v])%2
        for u in G:
            a=overlap(A,u,m)
            assert a%2==overlap({rep(x,m) for x in T},u,m)%2
            if (u+1)*K<m:
                assert a==sum(x*u<=K for x in A)
                total+=1
            if u%2 and (u+1)*(m-2*K-2)<m:
                assert overlap(T,u,m)==sum(x*u<=m-2*K-2 for x in T)
                total+=1
    return total

if __name__=="__main__":
    print("Short products:",sum(check(M,q) for M,q in
          [(5,11),(7,13),(11,23),(15,17),(15,29)]))
    S=set(range(2,7))
    assert [overlap(S,u,19)%2 for u in pairs(19)]==[1]+8*[0]
    A={x for x in pairs(205) if x<=8}
    assert [overlap(A,u,205) for u in (7,17)]==[1,0]
