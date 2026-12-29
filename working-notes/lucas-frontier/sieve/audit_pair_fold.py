"""Check every column as a planted solution and test the CRT identity separately."""
from math import gcd
from pair_fold import extend, run, pairs, offset

def B(d,u,a,j):
    return ((u-1)*j+a)//d+u*j//d+j//d+a//d

def planted(p,s):
    m=p*s
    units=[j for j in range(1,m) if gcd(j,m)==1]
    rows=[(d,u) for d in (p,s,m) for u in range(2,d) if gcd(u,d)==1]
    for a in range(m):
        def packed(d,u):
            return sum((B(d,u,a,j)%2)<<i for i,j in enumerate(units))
        data=units,rows,units,[packed(d,u) for d,u in rows]
        _,_,T=extend(p,s,data)
        O=offset(p,s,a,units)
        assert T[1:]==[packed(m,u)^O[u] for u in range(1,m)]
        ref=min(a,m-1-a)
        good=next((C for z,w,C in run(p,s,data) if z==ref),[])
        assert good==units,(p,s,a)
    return m*len(units)

def corners(p,s):
    m=p*s
    e=s*pow(s,-1,p)
    _,cases,T=extend(p,s)
    z=T[e]^T[m+1-e]
    for i,(l,sign) in enumerate(cases):
        w=1 if l==0 else sum(2*pow(l*k,-1,d)>d for d,r in ((p,s),(s,p)) for k in (1,r))%2
        assert w==((z>>i)&1),(p,s,l,sign)
    return len(cases)

if __name__=='__main__':
    print('Planted columns at all cutoffs',sum(planted(p,s) for p,s in pairs(80)))
    print('CRT target checks',sum(corners(p,s) for p,s in pairs(600)))
