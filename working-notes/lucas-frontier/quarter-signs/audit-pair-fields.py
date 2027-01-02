"""Check the paired terminal ranks directly in residue fields, independently
of the group-algebra orbit coordinates used by the signature programs."""
from functools import cache
from pathlib import Path
import runpy

util=runpy.run_path(str(Path(__file__).with_name("audit-many.py")))
rem,gcd,rank,bits,add=[util[n] for n in ("rem","gcd","rank","bits","add")]


def audit(p):
    f=next(i for i in range(1,p) if pow(2,i,p) in (1,p-1))
    assert pow(2,f,p)==p-1
    poly=(1<<p)-1
    reps=[]
    seen=set()
    for i in range(1,p):
        if i in seen:continue
        reps.append(i)
        cycle={i*pow(2,k,p)%p for k in range(2*f)}
        seen.update(cycle)
        g=gcd(poly,sum(1<<a for a in cycle))
        if g!=1:poly=g
    assert poly.bit_length()==2*f+1
    def mul(x,y):
        return rem(add(x<<j for j in bits(y)),poly)
    def inv(x):
        u,v,a,b=x,poly,1,0
        while u!=1:
            assert u
            if u.bit_length()<v.bit_length():
                u,v,a,b=v,u,b,a
            n=u.bit_length()-v.bit_length()
            u^=v<<n
            a^=b<<n
        assert mul(x,a)==1
        return rem(a,poly)
    def tr(x,n):
        z=0
        for _ in range(n):
            z=mul(z,z)^x
        assert z in (0,1)
        return z
    # Build F4 inside the field of size 2^(2f).
    if p in (1601,1889):
        for i in range(1,p):
            z=0
            for _ in range(f):
                t=mul(z,z)
                z=mul(t,t)^rem(1<<i,poly)
            if z>1:break
        assert mul(z,z)^z==1
        for h in (0,1,2):
            word=0
            for k,a in enumerate(reps):
                def root(j):
                    u=mul(z,rem(1<<(j*a%p),poly))
                    v=u^inv(u)
                    return v if not h else inv(v^(h%2))
                word |= tr(mul(root(1)^root(-2),root(4)^root(-8)),2*f)<<k
            print(p,"3p case",h,"terminal",word,flush=True)
            assert word
    if p!=113:return
    for h in (0,1,2):
        @cache
        def root(i):
            u=rem(1<<(i%p),poly)
            v=u^inv(u)
            return v if not h else inv(v^(h%2))
        def word(j):
            return sum(tr(mul(root(i)^root(2*i),root(j*i)^root(2*j*i)),f)<<k
                       for k,i in enumerate(reps))
        w=[word(j) for j in range(3,p//2)]
        print(p,"prime case",h,"rank",rank(w))
        assert rank(w)==(4 if h else 3)

if __name__=="__main__":
    assert __debug__
    for p in (113,1601,1889):audit(p)
