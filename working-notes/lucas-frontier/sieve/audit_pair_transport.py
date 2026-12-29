"""Direct four-floor rows, all lower equations and the original inverse targets.
Compare stage counts with pair_transport.txt. No orbit or threshold formulas.
"""
from pair_span import pairs,system
from collections import Counter
from pathlib import Path

def reduce_word(x,basis):
    while x and x.bit_length() in basis:
        x^=basis[x.bit_length()]
    return x

def test(ps):
    p,s=ps
    m=p*s
    U,R,C,T=system(p,s)
    groups=[sum(1<<i for i,(l,e) in enumerate(C) if l and pow(l,-1,s)==h)
            for h in range(1,s//2+1)]
    shifts=[[] for _ in range(m//2+1)]
    B=[]
    for i,(d,u) in enumerate(R):
        b=0
        for j in U:
            q=(u-1)*j
            b|=((q//d+u*j//d+j//d)%2)<<j
            if q%d:
                for a in range(d-q%d,m//2+1,d):
                    shifts[a].append((i,1<<j))
                for a in range(d,m//2+1,d):
                    shifts[a].append((i,1<<j))
        B.append(b)
    stats=Counter()
    for a in range(m//2+1):
        for i,x in shifts[a]:
            B[i]^=x
        piv={}
        W=[]
        bad=0
        for d0 in [m,s,p]:
            for (d,u),b,t in zip(R,B,T):
                if d!=d0:
                    continue
                while b and b.bit_length() in piv:
                    v,y=piv[b.bit_length()]
                    b^=v
                    t^=y
                if b:
                    piv[b.bit_length()]=b,t
                else:
                    bad|=t
                    W.append(t)
            stats[d0,'raw']+=len(C)-bad.bit_count()
            if d0==m:
                continue
            for h,M in enumerate(groups,1):
                q={}
                for t in reversed(W):
                    x=reduce_word(t&M,q)
                    if x:
                        q[x.bit_length()]=x
                if reduce_word(M,q):
                    stats[d0,'aff']+=1
                    if d0==p:
                        assert (p,s,a,h) in [(3,5,5,2),(7,11,20,5)]
    return p,s,stats[m,'raw'],stats[s,'raw'],stats[p,'raw'],stats[s,'aff'],stats[p,'aff']

def check77():
    from itertools import combinations
    p,s,a=7,11,20
    U,R,C,T=system(p,s)
    X=[1,2,3,8,12,13,16,17,19,27,29,30,36,39,43,47,50,52,58,59,61,64,67,68,72,73,76]
    def col(j):
        return sum(((((u-1)*j+a)//d+u*j//d+j//d+a//d)%2)<<i for i,(d,u) in enumerate(R))
    basis={}
    w=0
    for j in U:
        v=col(j)
        if j in X:
            w^=v
        v=reduce_word(v,basis)
        if v:
            basis[v.bit_length()]=v
    allowed=[l for l in U if pow(l,-1,s)==5]
    hits=[]
    for k in (1,3,5):
        for L in combinations(allowed,k):
            mask=sum(1<<C.index((l,1)) for l in L)
            goal=sum(((z&mask).bit_count()%2)<<i for i,z in enumerate(T))
            if reduce_word(goal,basis)==0:
                hits.append(L)
                assert w==goal
    assert hits==[(20,31,64)],hits
    print('Only attainable odd mixture at 77, a=20, c mod 11 = 5:',hits)

if __name__=='__main__':
    from multiprocessing import Pool
    check77()
    expected=[tuple(map(int,t.split())) for t in Path('pair_transport.txt').read_text().splitlines()[1:]]
    with Pool(3) as pool:
        actual=pool.map(test,pairs(600))
    assert actual==expected
    print('All stage counts agree for',len(actual),'pairs')
