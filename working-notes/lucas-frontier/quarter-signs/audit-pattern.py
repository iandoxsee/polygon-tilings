from random import Random
import runpy
from pathlib import Path
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('audit-many.py'))).items() if not k.startswith('_')})

def test(p,prime=False):
    f,r,b,n,H,C,W,g,poly=setup(p)
    assert g==3 and f%2==0
    mask=(1<<r)-1
    colors=[((b>>i)|(b<<(r-i)))&mask for i in range(r)]
    assert rank(colors)==r
    if prime:
        colors = sorted(C)
    size = len(colors)
    target = r*(size-1)
    def rows(z):
        hz = add(H[i] for i in bits(z))
        return [sum(((h>>j)&(z>>i)&1)<<i for i,h in enumerate(H)) ^ (hz & (1<<j))
                for j in range(r)]
    A = [rows(x) for x in colors]
    seed=Random(7329)
    coeff,off=[],[]
    used=0
    for i in range(150000 if prime else 5000):
        a,b1,c,d,e,f1=[seed.randrange(size) for _ in range(6)]
        def plus(x,y):return [u^v for u,v in zip(A[x],A[y])]
        rr,tt,ss=plus(a,d),plus(b1,e),plus(c,f1)
        mat=[(x^y) | x<<r for x,y in zip(rr,tt)] + [x | (x^y)<<r for x,y in zip(rr,ss)]
        null=left(mat)
        if len(null)!=2:continue
        used+=1
        for w in null:
            v,u=w>>r,w&mask
            def block(x,y,z):
                return ((u^v)<<(x*r))^(u<<(y*r))^(v<<(z*r))
            coeff.append(block(a,b1,c))
            off.append(block(a,b1,c)^block(d,e,f1))
        if used%max(200,target)==0 and min(rank(coeff),rank(off))==target:break
    print(p,"prime" if prime else "3q",r,size,i+1,used,rank(coeff),rank(off),target,flush=True)
if __name__=="__main__":
    assert __debug__
    print("q case r colours draws usable vertex edge target")
    for p in [353,641,4481,257]:
        test(p)
        if p in [641,4481]:
            test(p,True)
