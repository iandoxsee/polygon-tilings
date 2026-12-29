"""Reflection and compatibility tests for the three-divisor system, over F_2."""
from math import gcd
from pair_span import system, pairs

def dist(j,m):
    return min(j%m,-j%m)

def extend(p,s,data=None):
    """Restore the target at each nonzero nonunit. The left side needs offset()."""
    m=p*s
    U,rows,cases,targets=system(p,s) if data is None else data
    T=dict(zip(rows,targets))
    T[m,1]=T[p,1]=T[s,1]=0
    for r in (p,s):
        for x in range(1,r):
            z=T[r,x]
            for u in range(x,m,r):
                if gcd(u,m)==1:
                    z^=T[m,u]
                else:
                    hole=u
            T[m,hole]=z
    return [j for j in U if 2*j<m],cases,[0]+[T[m,u] for u in range(1,m)]

def reduce_rows(rows,initial):
    basis={}
    for b,w in rows:
        while b and b.bit_length() in basis:
            x,y=basis[b.bit_length()]
            b^=x
            w^=y
        if b:
            basis[b.bit_length()]=b,w
        else:
            initial &= ~w
            if initial==0:
                break
    return initial

def offset(p,s,a,U):
    m=p*s
    O=[0]*m
    for r in (p,s):
        l=m//r
        mask=sum(((j+j%r+a+a%r)%2)<<i for i,j in enumerate(U))
        for u in range(l,m,l):
            O[u]=mask
    return O

def run(p,s,data=None):
    m=p*s
    n=m//2
    U,cases,T=extend(p,s,data)
    # The two orientations of each position j represent a single folded bit Y.
    D=[(v,T[1+v]^T[m+1-v]) for v in range(2,n+1)]
    initial=(1<<len(cases))-1
    # The term [|vj| > a] changes once for each (v,j).
    changes=[[] for _ in range(n+1)]
    rows=[]
    for v,w in D:
        b=0
        for i,j in enumerate(U):
            k=dist(v*j,m)
            if k<=j:
                b|=1<<i
            changes[k].append((v-2,1<<i))
        rows.append((b,w))
    for a in range(n+1):
        for r,mask in changes[a]:
            b,w=rows[r]
            rows[r]=b^mask,w
        O=offset(p,s,a,U)
        folded=[(b^O[1+v]^O[m+1-v],w) for v,(b,w) in enumerate(rows,2)]
        active=reduce_rows(folded,initial)
        if not active:
            continue
        # For each v=1,...,n use the unreflected row, as a polynomial in Y.
        E=[0]
        for v in range(1,n+1):
            b=sum((((v*j+a)//m+(v+1)*j//m)%2)<<i for i,j in enumerate(U))
            E.append((b^O[v+1],T[v+1]))
        def constraints():
            if a<p:
                i,t=E[p]
                b,w=E[s]
                yield b^i,w^t
            # On each coset, translation by any column j only permutes
            # the cosets. If all have equal parity, the residual sums agree.
            seen=set()
            for g in U:
                H={1}
                x=g
                while x!=1:
                    H.add(x)
                    x=dist(x*g,m)
                key=frozenset(H)
                if key in seen:
                    continue
                seen.add(key)
                left=set(U)
                sums=[]
                while left:
                    z=min(left)
                    orbit={dist(x*z,m) for x in H}
                    left-=orbit
                    b=w=cnt=0
                    for x in orbit:
                        i,t=E[x]
                        b^=i
                        w^=t
                        cnt^=x>a
                    sums.append((cnt,b,w))
                if all(c==sums[0][0] for c,b,w in sums):
                    if sums[0][0]==0:
                        for c,b,w in sums:
                            yield b,w
                    else:
                        _,i,t=sums[0]
                        for c,b,w in sums[1:]:
                            yield b^i,w^t
                        if a<p:
                            yield E[p][0]^i,E[p][1]^t
            if a==n:
                yield from E[1:]
            if a==0:
                b,w=E[1]
                for i,t in E[2:]:
                    yield b^i,w^t
            for r in (p,s):
                l=m//r
                # A and C are the two interval kernels in the note.
                A=[x for x in U if x>a]
                C=range(a//l+1,r//2+1)
                if len(C)==r//2:
                    b,w=E[l]
                    for y in range(2,r//2+1):
                        i,t=E[l*y]
                        yield b^i,w^t
                if not C:
                    for y in range(1,r//2+1):
                        yield E[l*y]
                for y in range(1,r//2+1):
                    b=w=0
                    for x in C:
                        for z in U:
                            if (z*x-y)%r==0 or (z*x+y)%r==0:
                                i,t=E[z]
                                b^=i
                                w^=t
                    for x in A:
                        i,t=E[l*dist(y*pow(x,-1,r),r)]
                        b^=i
                        w^=t
                    yield b,w
        survivors=reduce_rows(folded+list(constraints()),active)
        yield a,active.bit_count(),[c for i,c in enumerate(cases) if survivors>>i&1]


def report(ps):
    p,s=ps
    left=list(run(p,s))
    return p,s,sum(w for a,w,C in left),[(a,C) for a,w,C in left if C]

if __name__=='__main__':
    from multiprocessing import Pool
    with Pool(3) as pool:
        for row in pool.imap(report,pairs(600)):
            print(*row,flush=True)
