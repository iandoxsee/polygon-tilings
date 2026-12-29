"""Check exact rational row pairs and sparse coincidences via four floors."""
from pair_span import pairs
from math import gcd

def run(p,s):
    m=p*s
    U=[j for j in range(1,m) if gcd(j,m)==1]
    expected=set()
    for k in (2,3):
        h=pow(k,-1,m)
        u,v=sorted([(1-h)%m,(1+h)%m])
        def upper(x,r):return int(2*(x%r)>r)
        for e in (-1,1):
            target=sum(upper(e*(pow(w,-1,r)-1),r) for w in (u,v) for r in (p,s,m))%2
            assert target==(k==3)
        expected.add((m//(k+1),u,v))
    changes=[[] for _ in range(m//2+1)]
    rows={}
    for u in U[1:]:
        z=0
        for j in U:
            c=(u-1)*j
            z|=((c//m+u*j//m)%2)<<j
            i=m-c%m
            if i<=m//2:changes[i].append((u,j))
        rows[u]=z
    actual=set()
    for a,delta in enumerate(changes):
        for u,j in delta:
            rows[u]^=1<<j
        seen={}
        for u,z in rows.items():
            for v in seen.get(z,[]):actual.add((a,v,u))
            seen.setdefault(z,[]).append(u)
    return sorted(t for t in actual-expected if 0<t[0]<m//2),sorted(expected-actual)
if __name__=='__main__':
    P=[(p,s) for p,s in pairs(600) if p>3]
    print(len(P),"pairs above 3 with product through 600")
    for p,s in P:
        extras,missing=run(p,s)
        assert not missing
        assert not extras, (p,s,extras)
    print("Exactly the two predicted interior row coincidences for every pair")
