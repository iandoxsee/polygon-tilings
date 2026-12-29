"""Check reduction of the compatibility defect to groups of 2-power order."""
from math import gcd
from pair_fold import dist, pairs
from pair_singular import defect, rank
from collections import Counter

def odd_part(x):
    return x//(x&-x)

def mask_map(values):
    return {x:1<<i for i,x in enumerate(sorted(set(values)))}

def first_moment(A,R):
    """R is in generator order. Return the first binomial sum nonzero on ker A."""
    r=rank(A)
    for k in range(len(R)):
        z=0
        for i,w in enumerate(R):
            if i&k==k:  # binom(i,k) is odd
                z^=w
        if rank(A+[z])!=r:
            return k,z
    return None,0

def powers(d,G):
    for g in G:
        L=[dist(pow(g,k,d),d) for k in range(len(G))]
        if len(set(L))==len(G):
            return L
    raise AssertionError('expected cyclic lower quotient')

def audit(ps):
    p,s=ps
    m=p*s
    n=m//2
    U=[j for j in range(1,n+1) if gcd(j,m)==1]
    M=len(U)
    changes=[[] for _ in range(n+1)]
    for v in range(1,n+1):
        for j,u in enumerate(U):
            changes[dist(u*v,m)].append((v,1<<j))
    rows=[(1<<M)-1]*(n+1)
    groups=[(m,U),(p,list(range(1,p//2+1))),(s,list(range(1,s//2+1)))]
    # The odd part of the folded group order kills precisely its odd subgroup.
    # In each fiber, sum the columns. Equal output coordinates are then redundant.
    quot=[]
    for d,D in groups:
        r=odd_part(len(D))
        quot.append({x:dist(pow(x,r,d),d) for x in D})
    ix=mask_map(quot[0].values())
    folded=[0]*(n+1)
    weights=[0,0,0]
    index=[mask_map(q.values()) for q in quot]
    for v,h in enumerate(changes):
        for y,b in h:
            folded[y]^=ix[quot[0][U[b.bit_length()-1]]]
    for i,(d,D) in enumerate(groups):
        for x in D:
            weights[i]^=index[i][quot[i][x]]
    select=[]
    for i,(d,D) in enumerate(groups):
        pick={quot[i][x]:x*(m//d) for x in D}
        select.append(list(pick.values()) if i==0 else [pick[x] for x in powers(d,pick)])
    stats=Counter()
    for a in range(n+1):
        for v,b in changes[a]:
            rows[v]^=b
            folded[v]^=ix[quot[0][U[b.bit_length()-1]]]
        if a:
            for i,(d,D) in enumerate(groups):
                l=m//d
                if a%l==0 and a//l in quot[i]:
                    weights[i]^=index[i][quot[i][a//l]]
        full=defect(*([rows[x*(m//d)] for x in D] for d,D in groups))
        T,P,S=([folded[x] for x in I] for I in select)
        small=defect(T,P,S)
        j,b=first_moment(T,P)
        k,c=first_moment(T,S)
        coupled=bool(b and c and rank(T+[b^c])==rank(T))
        assert coupled==small,(p,s,a,j,k)
        if coupled:
            stats['moments',j,k]+=1
        assert full==small and full in (0,1),(p,s,a,full,small)
        A,B,C=weights
        if p%4==3 or s%4==3:
            assert full==int(not A and bool(B) and bool(C)),(p,s,a)
            kind='one_odd'
        else:
            kind='both_even'
        if A.bit_count()%2 or not B or not C:
            assert full==0
        if not A and B and C:
            assert full==1
        stats[kind,'total']+=1
        stats[kind,'coupled']+=full
        stats[kind,'nonzero_upper']+=int(full and A!=0)
    return stats

if __name__=='__main__':
    from multiprocessing import Pool
    with Pool(3) as pool:
        stats=sum(pool.map(audit,pairs(600)),Counter())
    print('lower group orders | cutoffs | coupled | coupled with nonzero upper projection')
    for tag in ['one_odd','both_even']:
        print(tag,*(stats[tag,k] for k in ['total','coupled','nonzero_upper']))
    print('first nonzero moments (p, s) | coupled cutoffs')
    for key in sorted(k for k in stats if k[0]=='moments'):
        print(key[1:],stats[key])
