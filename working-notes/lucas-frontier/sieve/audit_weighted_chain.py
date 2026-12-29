"""Check the obstruction by expanding modulo Y^(dL)-1, a stronger identity."""

def mulstep(a,b,n):
    # multiplication by 1+Y^b
    return a ^ {(j+b)%n for j in a}

def example(p,L,d):
    n=d*L
    g=next(u for u in range(1,p) if len({pow(u,i,p) for i in range(p-1)})==p-1)
    eta=pow(g,n*d//p,n*d)
    t=pow(eta,(p-1)//4,n)
    t+=n if not t%2 else 2*n
    assert t%2 and t>n and (t*t+1)%n==0
    U=[pow(eta,i,n*d) for i in range((p-1)//2)]
    b={u:pow(u,-1,n) for u in U}
    a={u:(((u%d)*pow(u,-1,n*d)-1)//d)%n for u in U}
    C={}
    for v in U:
        if v in C:continue
        u=next(u for u in U if b[u] in {t*b[v]%n,-t*b[v]%n})
        assert u!=v and u not in C
        C[u]=range(t)
        correction=0 if b[u]==t*b[v]%n else t*b[v]
        C[v]=[(a[u]+correction-a[v])*v%n]
    total=set()
    for u in U:
        A=set()
        for i in C[u]:A^={(a[u]+i*b[u])%n}
        for v in U:
            if v!=u:A=mulstep(A,t*b[v],n)
        assert A
        total^=A
    assert not total
    print(p,L,d,t)
for p in [5,13,17,29,37,41]:
    for L in [p,p*p]:example(p,L,p)
