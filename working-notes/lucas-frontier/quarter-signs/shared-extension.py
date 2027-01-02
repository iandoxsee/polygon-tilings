"""Uniform attachment test at 8729. Use SymPy and enabled assertions."""
from math import gcd, lcm
from itertools import product
from pathlib import Path
from runpy import run_path
from sympy import isprime
h=run_path(str(Path(__file__).with_name("shared-residues.py")))
p=197

def rank(V):
    B={}
    for y in V:
        while y:
            i=y.bit_length()
            if i in B:y^=B[i]
            else:B[i]=y;break
    return len(B)

def allowed(q):
    a=q if q%7==1 else -q
    return (isprime(q) and a%7==1 and pow(a,7,29)==1 and pow(a,21,43)==1
            and a%8729!=1 and pow(q,2,196) in (1,195) and pow(q,6,198) in (1,197))

def seed(q):return allowed(q) and q%280 in (1,279) and q%282 in (1,281)

def powers(x):
    r=[2,x]
    for _ in range(197):r.append((r[-1]*x-r[-2])%p)
    return r

def obstruction(y):
    # Equal across the C2 pairs, even parity along C4 on their first coordinates.
    return ((y^(y>>1))&0x555555)|(((y^(y>>2)^(y>>4)^(y>>6))&0x010101)<<1)

def certify(R):
    cover=set()
    for m,k,count,maxdim in [(196,2,99,1),(198,6,100,5)]:
        G=[i for i in range(1,m//2) if pow(i,k,m) in (1,m-1)]
        assert len(G)==k
        V={x for x in range(p) if powers(x)[m]==2}
        assert len(V)==count
        cover|=V
        dims=[]
        for x in V:
            C=powers(x)
            W=[R[C[i]]^R[x] for i in G]
            assert rank(W)==rank(map(obstruction,W))
            dims.append(rank(W))
        assert max(dims)==maxdim
        print("torus",m,"exponents",G,"traces",count,"maximum dimension",maxdim)
    assert cover==set(range(p))

def main():
    assert __debug__
    Ps=list(h['polys'](p))
    def raw(x):
        y=0
        for i,P in enumerate(Ps):
            z=0
            for a in P:z=(z*x+a)%p
            assert z
            y|=(pow(z,p//2,p)==p-1)<<i
        return h['cycle'](y)^h['cycle'](h['cycle'](y))
    certify([raw(x) for x in range(p)])
    assert seed(29017801) and all(map(allowed,[28027,49391,54979]))
    assert gcd(29017801,lcm(8729,196,198,280,282))==1
    for r in (p,281):
        assert isprime(r) and r%7==1 and pow(r,7,29)==pow(r,21,43)==1
        assert pow(r,21,8729)==1
    assert h['detector'](281)==0
    assert h['detector'](197)!=0
    for w,N,b in [((1,4,0),29,(1,0,0)),((2,-3,0),-43,(1,1,1))]:
        assert h['norm'](w)==N
        assert all((i-j)%4==0 for i,j in zip(w,h['mul'](b,b)))
        roots=[i for i in range(281) if (i**3+i*i-2*i-1)%281==0]
        v=[pow(w[0]+w[1]*i,140,281) for i in roots]
        assert len(roots)==3 and set(v)=={1,280}
        print("norm",N,"characters at 281",v)
    print("example seed 29017801, other factors 28027 49391 54979")
if __name__=='__main__':main()
