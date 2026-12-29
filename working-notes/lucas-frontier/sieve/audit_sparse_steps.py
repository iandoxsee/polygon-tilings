"""Exact verification for sparse-steps.md. Python 3 and SymPy. Do not use -O."""
from collections import Counter
from sympy import primerange, primitive_root

def divisor(q,g):
    h=q//2
    v=bytearray((h+7)//8)
    y=1
    for i in range(h):
        a,y=divmod(g*y,q)
        v[i//8]|=(a&1)<<(i%8)
    assert y==q-1
    a,b=(1<<h)+1,int.from_bytes(v,'little')
    while b:
        if a<b:
            a,b=b,a
        a^=b<<(a.bit_length()-b.bit_length())
        if not a:
            return b
    return a

def columns(q,g,G):
    # Coordinates of T^i mod G, at residues +g^i and -g^i
    A=[0]*q
    y=w=1
    for _ in range(q//2):
        assert not A[y]
        A[y]=A[-y]=w
        y=g*y%q
        w<<=1
        if w.bit_length()==G.bit_length():
            w^=G
    assert w==1
    return A

def test(A,p,d):
    # Use rows where x,x+1,x+p,x+p+1 all lie in [1,q-1].
    todo=9
    piv=[0]*(d+1)
    rank=0
    for x in range(1,len(A)-p-1):
        v=A[x]^A[x+1]^A[x+p]^A[x+p+1]
        while v:
            k=v.bit_length()
            if piv[k]:
                v^=piv[k]
            else:
                piv[k]=v
                rank+=1
                if rank==d:
                    todo-=1
                    if not todo:
                        return x
                    rank=0
                    piv=[0]*(d+1)
                break
    raise ValueError((len(A),p,d,todo))

def period(G,h):
    # Order of T in the quotient ring. It divides h.
    from sympy import factorint
    for r in factorint(h):
        while h%r==0:
            a=(1<<(h//r))+1
            while a.bit_length()>=G.bit_length():
                a^=G<<(a.bit_length()-G.bit_length())
            if a:
                break
            h//=r
    return h

ps=list(primerange(3,104977))
def verify(q):
    g=int(primitive_root(q))
    if g%2==0:
        g+=q
    G=divisor(q,g)
    d=G.bit_length()-1
    if not d:
        return "full",0,0,d
    if (q-1)//period(G,q//2)>=64:
        return "period",0,0,d
    A=columns(q,g,G)
    pairs=last=0
    for p in ps:
        if p>=q:
            break
        pairs+=1
        last=max(last,test(A,min(p,q-p),d))
    return "rows",pairs,last,d

if __name__=="__main__":
    from multiprocessing import Pool
    qs=[q for q in ps if q>251]
    with Pool(3) as pool:
        results=list(pool.imap(verify,qs,4))
    typ,pairs,last,degree=zip(*results)
    print(len(qs), sorted(Counter(typ).items()),sum(pairs),max(last),max(degree))
