"""Recompute the auxiliary certificates by direct enumeration and modular norms."""
from pathlib import Path
from runpy import run_path
from math import prod
from sympy import primerange, primitive_root

here=Path(__file__).parent
xs=run_path(str(here/'period-units.py'))['generators']

def check(p,d,r):
    base=[q for q in primerange(501) if pow(q,(p-1)//d,p)==1]
    primes=[l for l in primerange(400000) if l%p==1][:len(base)+10]
    assert any(l%4==3 for l in primes)
    rows=[]
    residues=[0]*len(xs[p])
    mod=1
    for l in primes:
        z=pow(int(primitive_root(l)),(l-1)//p,l)
        roots=[pow(z,i,l) for i in range(p)]
        assert len(set(roots))==p
        orbit=[pow(2,i,p) for i in range(p-1)]
        eta=[(roots[i]+roots[-i])%l for i in orbit[:p//2]]
        co=[eta[i::r] for i in range(r)]
        # 0 means zero, the other two values encode the Legendre symbol.
        chi=bytearray([2])*l
        for i in range(1,l):chi[i*i%l]=1
        chi[0]=0
        for c in [None,1,-1]:
            cand=list(range(l))+[None]
            for part in co:
                data=[(a,1 if c is None else chi[(c-a)%l]) for a in part]
                assert all(b for _,b in data)
                def passes(t):
                    bit=0
                    for a,b in data:
                        v=1 if t is None else chi[(t-a)%l]
                        if not v:continue
                        val=1 if v==b else 2
                        if bit and bit!=val:return False
                        bit=val
                    return True
                cand=[t for t in cand if passes(t)]
            assert cand==([2,l-2,None] if c is None else [c%l])
            for t in cand:
                val={chi[((1 if t is None else t-a)*(1 if c is None else c-a))%l] for a in eta}
                assert val in ({1},{2})
        periods=[sum(roots[i] for i in orbit[j::d])%l for j in range(d)]
        block=[0]*d
        for i,x in enumerate(xs[p]):
            y=[sum(a*periods[(j+k)%d] for k,a in enumerate(x))%l for j in range(d)]
            assert all(y)
            residues[i]+=mod*((prod(y)-residues[i])*pow(mod,-1,l)%l)
            for j in range(d):
                for k in range(d):
                    block[j]=2*block[j]+(chi[y[(j+k)%d]]!=chi[y[(j+k+1)%d]])
        rows.extend(block)
        mod*=l
    for x,n in zip(xs[p],residues):
        assert 2*((p-1)*max(map(abs,x)))**d < mod
        a=min(n,mod-n)
        assert a
        for q in list(primerange(501))+[p]:
            while a%q==0:a//=q
        assert a==1
    rank=0
    while any(rows):
        x=max(rows)
        rows=[min(y,y^x) for y in rows]
        rank+=1
    assert rank==(d-1)*(1+len(base))
    print(p,'direct screens',3*len(primes),'CRT norms',len(xs[p]),'transpose rank',rank,flush=True)
if __name__=='__main__':
    assert __debug__
    check(827,7,7)
    check(941,5,10)
