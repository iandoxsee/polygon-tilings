"""Span checks and a direct shared-cutoff example. Python 3.10+."""
from math import gcd,prod
from variable import floors, frac
from sympy import isprime


def basis(L):
    tests=[(a,b) for a in range(1,L+1) for b in range(1,L+1)
           if L%(a*b)==0 and gcd(a,b)==1 and a*b>1]
    rows={}
    V=0
    for x in range(1,2*L*L):
        change=int(x%L==0)
        for i,(a,b) in enumerate(tests,1):
            val=0
            if a*x%L==0:
                w=a*x//L
                z=w*pow(b,-1,a)%a
                val^=(((2*w-2*a-b*z)//(a*b))+int(z>0))&1
            change|=val<<i
        V^=change
        v,used=V,{x}
        while v:
            j=v.bit_length()
            if j not in rows:
                rows[j]=v,used
                break
            y,other=rows[j]
            v^=y
            used^=other
        if len(rows)==len(tests)+1:break
    print('L',L,'tests',len(tests)+1,'rank',len(rows))
    assert len(rows)==len(tests)+1
    return tests,rows


def prime(n,step):
    while not isprime(n):n+=step
    return n


def example():
    L,R=4,8
    tests,rows=basis(L)
    ps=[]
    for _ in range(3):
        low=(L*R+1)*prod(ps)*(1 if ps else 8)
        M=8*L*R
        ps.append(prime(M*((low+M-1)//M)+1,M))
    h=prod(ps)
    q=prime((L*R+2)*h-1,h*R)
    ds=[1]
    for p in ps:ds += [p*d for d in ds]
    target=0
    raw=[(-1,1)]+tests
    for i,(a,b) in enumerate(raw):
        r=a*pow(b,-1,q)%q
        target|=(int(2*pow(r,-1,q)>q)^int(pow(r,(q-1)//2,q)==q-1))<<i
    # XOR out the fixed d=1 cell. All other cells may be assigned.
    def vec(x):
        F=lambda a,b:frac(L,-1,1,2,x,1,2*L-1,a,b)
        return ((1-x//L)%2)+2*sum((F(a,b)^F(1,1))<<j for j,(a,b) in enumerate(tests))
    v=target^vec(L//2-1)^vec(0)
    cells=set()
    while v:
        y,other=rows[v.bit_length()]
        v^=y
        cells^=other
    coords=sorted(cells)+[0]*(len(ds)-1-len(cells))
    # Lower bound after each step represented by lo/(L*prev).
    prev,lo=8,4*L-2
    for d,x in zip(sorted(ds)[1:],coords):
        u=(lo*d+prev-1)//prev
        nxt=u+(x-u)%(L*R)
        assert (nxt+1)*prev<=(lo+1)*d
        prev,lo=d,nxt
    z_num=(4*L-3)*(h-1)//(8*L)
    offset=h+z_num
    A=(lo*q-L*offset+L*h*R-1)//(L*h*R)
    k=h*A*R+offset
    assert 1 < q and q<2**64 and all(p<2**64 for p in ps)
    assert (4*L-2)*h*q<=8*L*k<(4*L-1)*h*q
    assert 0<((q-1)*k)%(2*h*q)<h*q<((q+1)*k)%(2*h*q)
    assert L*(q+1)*k//(h*q)%(L*R)==2*L-1
    assert all(d*k//h%R==1 for d in ds)
    assert 0<2*k<h*q
    assert [L*d*k//(h*q)%(L*R) for d in sorted(ds)[1:]]==coords
    out=0
    for i,(a,b) in enumerate(raw):
        r=a*pow(b,-1,q)%q
        for d in ds:
            j=k//(h//d)
            t=pow(d,-1,q)
            out^=(floors(q,t*r,j)^floors(q,t,j))<<i
    assert target==out
    print('primes',ps,'q',q,'k',k)
    print('real',bin(out),'target',bin(target))


if __name__=='__main__':
    example()
    for L in [8,12,24,36,60,120,180,240,420]:basis(L)
