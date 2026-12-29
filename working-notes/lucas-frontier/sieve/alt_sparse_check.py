"""Optional cross-check for 251 < q < 5001. Run next to audit_sparse_steps.py.

Compute signature rank from full cyclic matrices, verify the predicted
annihilator against the original unit signs, check periods by iteration,
and test the row weight on a sample of nonzero linear functionals.
Expected output 615 89 105573. Uses production routines for comparison.
"""
import audit_sparse_steps as src
from sympy import primerange,primitive_root
def rank(rows):
    v={}
    for r in rows:
        while r:
            k=r&-r
            if k not in v:
                v[k]=r
                break
            r^=v[k]
    return len(v)
count=cnt=extra=0
for q in primerange(253,5001):
    g=int(primitive_root(q))
    if not g%2:g+=q
    h=q//2
    seq=[pow(g,i,q) for i in range(h)]
    row=sum(1<<i for i,x in enumerate(seq) if g*x%(2*q)>=q)
    shifts=[((row<<i)|(row>>(h-i)))&((1<<h)-1) for i in range(h)]
    G=src.divisor(q,g)
    d=G.bit_length()-1
    assert d==h-rank(shifts),(q,d)
    count+=1
    if not d:continue
    cnt+=1
    A=src.columns(q,g,G)
    L=[A[x] for x in seq]
    # Test annihilator using original signs and direct addition.
    tot=0
    for i,x in enumerate(L):
        if row>>i&1:tot^=x
    assert not tot
    j=next(i for i in range(1,h+1) if A[pow(g,i,q)]==1)
    assert j==src.period(G,h)
    if (q-1)//j >=64:continue
    for p in primerange(3,q):
        pp=min(p,q-p)
        bound=src.test(A,pp,d)
        data=[A[x]^A[x+1]^A[x+pp]^A[x+pp+1] for x in range(1,bound+1)]
        for mask in range(1,min(1<<d,32)):
            assert sum((x&mask).bit_count()%2 for x in data)>=9
            extra+=1
print(count,cnt,extra)
