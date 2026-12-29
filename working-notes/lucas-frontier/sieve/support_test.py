from sympy import factorint, primerange, primitive_root
def support(p):
    """Digits missed by the common operator. The pair (-1,-1) flags the endpoint test."""
    h = p//2
    mask = (1 << (2*h))-1
    v = int(primitive_root(p))
    labels = [1]
    for i in range(1, 2*h):
        labels.append(labels[-1]*v % p)
    idx = {u:i for i,u in enumerate(labels)}

    def T(b,r):
        i = idx[r % p]
        return (b >> i) ^ ((b << (p-1-i)) & mask)

    H = int(''.join(str(int(x>h)) for x in labels[::-1]),2)
    I = int(''.join(str(int(labels[-i]>h)) for i in reversed(range(2*h))),2)
    U = I ^ T(I,2)
    generators = [labels[2*h//ell] for ell in factorint(h) if ell>2]
    allowed = (0,mask,mask//3,2*(mask//3))
    def product(W):
        for z in generators:
            W ^= T(W,z)
        return W
    if not generators or product(U) in (0,mask):
        yield (-1,-1)
        return
    A = B = V = 0
    for g in range(h):
        for e in (0,1):
            if e:
                B ^= T(H,g-h)
                V ^= T(I^A,g-h)
            if g>0:
                if product(V) in allowed:
                    yield (g,e)
        A ^= T(H,g+1)
        V ^= T(U^B,g+1)



good=[]; bad=[]
for p in primerange(7,5001):
    d=list(support(p))
    if d:
        bad.append((p,len(d),d[:6]))
    else:good.append(p)
print("passed",len(good),"exceptions",bad)
assert len(good)==663 and [p for p,_,_ in bad]==[17,31,257]
