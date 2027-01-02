"""Synthetic checks of the deck translation and linear twist argument over F_2."""
from random import Random
from collections import Counter
from functools import reduce
from operator import xor

def add(rows):
    return reduce(xor,rows,0)

def rank(rows):
    piv={}
    for x in rows:
        while x:
            k=x.bit_length()
            if k not in piv:
                piv[k]=x
                break
            x^=piv[k]
    return len(piv)

def run(m,seed,style):
    # W has 3 bits per sheet. y=1. W downstairs maps 1,2,4 to 0,1,2.
    # Use translation equivariant observations on the full space by convolution.
    rng=Random(seed)
    n=1<<m
    M=[[rng.randrange(16) for _ in range(3)] for i in range(n)]
    for j,t in enumerate([0,1,2]):
        M[0][j]^=t^add(row[j] for row in M)
    if style=="zero":
        for row in M:row[0]=0
    if style=="forced":
        for i,row in enumerate(M):row[0]=0
        for b in range(min(m,2)):
            M[1<<b][0]^=4<<b
            M[0][0]^=4<<b
    def obs(a):
        return [add(M[i^j][k] for j in range(n) for k in range(3) if a[j]>>k&1)
                for i in range(n)]
    def pack(a):return sum(v<<(4*i) for i,v in enumerate(a))
    cols=[pack(obs([(1<<k) if j==i else 0 for j in range(n)]))
          for i in range(n) for k in range(3)]
    def apply(w):
        return add(col for j,col in enumerate(cols) if w>>j&1)
    def char(i,u):return (i&u).bit_count()%2
    # Compute each column on a single two-sheet quotient by folding the kernel.
    omega=[]
    for b in range(m):
        l=add(M[i][0] for i in range(n) if i>>b&1)
        v=obs([i>>b&1 for i in range(n)])
        assert set(v)=={l}
        omega.append(l>>2) # quotient by downstream image spanned by 1,2
    defect=m-rank(omega)
    ker=3*n-rank(cols)
    assert (ker==1)==(defect==0)
    # Everywhere even kernel vanishes for parity map (x,y,z) -> (x+z,y).
    assert rank([cols[3*i]^cols[3*i+2] for i in range(n)])==n
    for u in range(n):
        val=add(omega[b] for b in range(m) if u>>b&1)
        sol=[a for a in range(8) if not any(obs([a^char(i,u) for i in range(n)]))]
        assert len(sol)==(0 if val else 2)
    if m<=2:
        count=0
        for w in range(1<<(3*n)):
            if apply(w):continue
            a=[w>>(3*i)&7 for i in range(n)]
            par=[(v&3)^(v>>2) for v in a]
            for u in range(n):
                if all(v==par[0]^char(i,u) for i,v in enumerate(par)):
                    assert all(v==a[0]^char(i,u) for i,v in enumerate(a))
                    count+=1
        assert count==1<<(1+defect)
    return defect,ker

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    for m in (1,2,3,4):
        res=Counter(run(m,s,style) for s in range(12) for style in ('zero','forced','random'))
        print('sheet bits',m,'(undetected dimension, full kernel dimension):',dict(sorted(res.items())))
