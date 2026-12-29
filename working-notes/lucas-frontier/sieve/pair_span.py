"""Two divisor projections and their joint binary linear system. Python 3.10+."""
from math import gcd, isqrt
from itertools import combinations

def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))

def pairs(limit):
    return [(p,r) for p,r in combinations([n for n in range(3,limit//3+1,2) if prime(n)],2)
            if p*r<=limit]

def system(p,r):
    m=p*r
    U=[x for x in range(1,m) if gcd(x,m)==1]
    levels=[p,r,m]
    rows=[(d,u) for d in levels for u in range(2,d) if gcd(u,d)==1]
    def bit(d,u,l,e):
        b=0
        for v in levels:
            if d%v:continue
            if not l and d==m:
                b ^= 2*((e*(pow(u,-1,v)-1))%v)>v
            else:
                c=(l or 1)*(m//d)
                b ^= (2*pow(c*u,-1,v)>v)^(2*pow(c,-1,v)>v)
        return b
    cases=[(0,-1),(0,1)]+[(l,1) for l in U]
    targets=[sum(bit(d,u,l,e)<<i for i,(l,e) in enumerate(cases)) for d,u in rows]
    return U,rows,cases,targets

def eliminate(p,r):
    m=p*r
    U,rows,cases,T=system(p,r)
    # Column j in the binary matrix is packed into the j-th bit of each row.
    C=[0]*len(rows)
    changes=[[] for _ in range(m)]
    for i,(d,u) in enumerate(rows):
        for j in U:
            z=(u-1)*j
            if (z//d+u*j//d+j//d)%2:C[i]^=1<<j
            if z%d:
                for a in range(d-z%d,m,d):changes[a].append((i,1<<j))
                for a in range(d,m,d):changes[a].append((i,1<<j))
    for a in range(m):
        for i,mask in changes[a]:C[i]^=mask
        basis={}
        reject=0
        for i,(x,w) in enumerate(zip(C,T)):
            while x:
                b=x.bit_length()
                if b not in basis:
                    basis[b]=x,w
                    break
                z,f=basis[b]
                x^=z
                w^=f
            else:reject|=w
            if reject==(1<<len(cases))-1:break
        for i,c in enumerate(cases):
            if not reject>>i&1:yield a,c

if __name__=='__main__':
    problems=pairs(300)
    total=0
    print('Pairs tested',len(problems))
    for p,r in problems:
        total+=p*r*(2+(p-1)*(r-1))
        left=list(eliminate(p,r))
        if left:print('unresolved',p,r,left,flush=True)
    print('systems tested',total)
