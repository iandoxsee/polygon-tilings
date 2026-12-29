"""Check full row rank, the two-column recovery and the reconstruction."""
from pair_span import pairs, system
from pair_singular import rank

def ranks(ps):
    p,s=ps
    for t in [-2,0,2]:
        Y=[y for y in range(s) if (p*y-t)%s]
        A=[sum(((s*x//p+p*y//s+int(s*x+p*y>=p*s))%2)<<y for y in Y)
           for x in range(p) if (s*x-t)%p]
        assert rank(A)==p-1,(p,s,t)

def direct(ps):
    p,s=ps
    m=p*s
    U,R,C,T=system(p,s)
    raw=dict(zip(R,T))
    for d in p,s,m:
        raw[d,1]=0
    S,P=pow(s,-1,p),pow(p,-1,s)
    I=range(1,p)
    K=range(1,s)
    grid={(i,k):raw[m,(s*S*i+p*P*k)%m] for i in I for k in K}
    if m==77:
        mask=sum(1<<C.index((l,1)) for l in [20,31,64])
        mixed=[sum(((grid[i,k]&mask).bit_count()%2)<<k for k in K) for i in I]
        assert rank(mixed)==6
    for idx,(L,e) in enumerate(C):
        B={ik:(b>>idx)&1 for ik,b in grid.items()}
        assert rank([sum(B[i,k]<<k for k in K) for i in I])==p-1
        if not L:
            continue
        b=2*pow(L*p,-1,s)%s
        j=b*pow((s+p-1)//p,-1,s)%s
        v={i:B[i,b]^B[i,j] for i in I}
        assert [i for i in I if not v[i]]==[-2*pow(L*s,-1,p)%p]
        lower={x:sum(v[i]*((i*pow(x,-1,p)%p)+i) for i in I)%2 for x in I}
        assert all(lower[x]==(raw[p,x]>>idx)&1 for x in I)
        classes={k:p*(b*pow(k,-1,s)%s)//s for k in K}
        rows={}
        for i in I:
            z=[lower[i*S%p]^lower[i]]
            for a in range(1,p):
                z.append(z[-1]^v[i*a%p])
            rows[i]=z
        constant=rows[1][classes[1]]
        assert all(B[i,k]==rows[i][classes[k]]^constant for i,k in B)
    return len(C)

if __name__=='__main__':
    from multiprocessing import Pool
    with Pool(3) as pool:
        pool.map(ranks,pairs(7000))
        print('Compressed tables:',len(pairs(7000)),'prime pairs, three shifts each')
        print('Direct inverse targets checked:',sum(pool.map(direct,pairs(600))))
