"""Audit the CRT table, two-column decoder, and lower orbit equations.
All cases use the same row operations. The ordinary cases also test affine
combinations of columns with a fixed inverse residue at the larger prime.
"""
from math import gcd
from pair_span import pairs
from collections import Counter

def reference(p,s):
    m=p*s
    U=[i for i in range(1,m) if gcd(i,m)==1]
    labels=[(0,-1),(0,1)]+[(i,1) for i in U]
    masks={d:[0]*d for d in (p,s,m)}
    S=pow(s,-1,p)
    P=pow(p,-1,s)
    lifts={(i,j):(s*S*i+p*P*j)%m for i in range(1,p) for j in range(1,s)}
    for index,(L,e) in enumerate(labels):
        c=pow(L or 1,-1,m)
        w,b=(2*c,0) if L else (2*e,-2*e)
        def high(d,x):
            return int(2*(x%d)>d)
        def labels_at(r,inv):
            return {u:(inv*(w*pow(u,-1,r)+b))%r for u in range(1,r)}
        def extra(r,u):
            h=pow(u,-1,r)
            return high(r,c*h)^high(r,c) if L else high(r,e*(h-1))
        x,y=labels_at(p,S),labels_at(s,P)
        row={u:(x[u]%2)^extra(p,u) for u in x}
        col={v:(y[v]%2)^extra(s,v)^(high(m,c) if L else 0) for v in y}
        for (i,j),u in lifts.items():
            bit=row[i]^col[j]^int(s*x[i]+p*y[j]>=m)
            masks[m][u]|=bit<<index
        for r,l in [(p,s),(s,p)]:
            z=c*pow(l,-1,r)
            for u in range(1,r):
                bit=high(r,z*pow(u,-1,r))^high(r,z)
                masks[r][u]|=bit<<index
        if L:
            # Check the distinguished row and the exact column contrast.
            b0=next(j for j in y if y[j]==1)
            b1=next(j for j in y if y[j]==(s+p-1)//p)
            hits=[i for i in x if (((masks[m][lifts[i,b0]]^masks[m][lifts[i,b1]])>>index)&1)
                  != (col[b0]^col[b1])]
            assert hits==[(-2*c*S)%p]
    return U,labels,masks

def orbits(r,l):
    left=set(range(1,r))
    while left:
        x=min(left)
        if x!=1:
            yield x
        while x in left:
            left.remove(x)
            x=x*l%r

def in_span(rows,mask):
    pivots={}
    goal=mask
    for row in rows:
        t=row&mask
        while t and t.bit_length() in pivots:
            t^=pivots[t.bit_length()]
        if t:
            pivots[t.bit_length()]=t
        while goal and goal.bit_length() in pivots:
            goal^=pivots[goal.bit_length()]
        if not goal:
            return True
    return False

def test(ps):
    p,s=ps
    m=p*s
    U,C,T=reference(p,s)
    masks=[sum(1<<i for i,(l,e) in enumerate(C) if l and pow(l,-1,s)==k)
           for k in range(1,s//2+1)]
    # At a=0 a row is given by the four floors. Update at the breakpoints.
    changes=[[] for _ in range(m//2+1)]
    coeff=[]
    def append(b,points):
        for a,w in points:
            changes[a].append((len(coeff),w))
        coeff.append(b)
    def floor_row(d,u):
        b=0
        points=[]
        for j in U:
            w=(u-1)*j
            b|=((w//d+u*j//d+j//d)%2)<<j
            if w%d:
                for a in range(d-w%d,m//2+1,d):
                    points.append((a,1<<j))
                for a in range(d,m//2+1,d):
                    points.append((a,1<<j))
        append(b,points)
    batches={}
    batches[m]=[]
    for u in U[1:]:
        batches[m].append((len(coeff),T[m][u]))
        floor_row(m,u)
    for r,l in ((s,p),(p,s)):
        batches[r]=[]
        for x in range(1,r):
            v=l*x%r
            rhs=int(v==1 or v==2) | (int(v!=2)<<1)
            batches[r].append((len(coeff),rhs))
            # f_m((lx-1)j+a)+f_r((x-1)j+a). The +a parities cancel.
            b=0
            points=[]
            for j in U:
                for d,z in [(m,(l*x-1)*j),(r,(x-1)*j)]:
                    b^=(z%d%2)<<j
                    for a in range(d-z%d,m//2+1,d):
                        points.append((a,1<<j))
            append(b,points)
        for x in orbits(r,l):
            batches[r].append((len(coeff),T[r][x]))
            floor_row(r,x)
    stats=Counter()
    for a in range(m//2+1):
        for i,k in changes[a]:
            coeff[i]^=k
        pivots={}
        checks=[]
        bad=0
        for d in (m,s,p):
            for i,t in batches[d]:
                b=coeff[i]
                while b and b.bit_length() in pivots:
                    v,w=pivots[b.bit_length()]
                    b^=v
                    t^=w
                if b:
                    pivots[b.bit_length()]=b,t
                else:
                    bad|=t
                    checks.append(t)
            stats[d,'raw']+=len(C)-bad.bit_count()
            if d!=m:
                stats[d,'aff']+=sum(not in_span(checks,M) for M in masks)
    return p,s,stats[m,'raw'],stats[s,'raw'],stats[p,'raw'],stats[s,'aff'],stats[p,'aff']

if __name__=='__main__':
    from multiprocessing import Pool
    print('p s top plus_s all affine_plus_s affine_all')
    with Pool(3) as pool:
        for line in pool.imap(test,pairs(600)):
            print(*line,flush=True)
