"""Check the local calculation with CRT trace coordinates and cyclic prefix sums.
Reads only the four labels of each check and compares the final data."""
from pathlib import Path
from functools import reduce,cache
from operator import xor
from math import gcd
import ast
from sympy import factorint

def add(xs):return reduce(xor,xs,0)
def check(p,h,k,g):
    fold=lambda i:min(i%p,-i%p)
    U=[i for i in range(1,p//2+1) if gcd(i,p)==1]
    d=len(U)
    H=[fold(pow(g,i,p)) for i in range(h)]
    assert len(set(H))==h and fold(g**h)==1 and k not in H
    def parts(G):
        return sorted({tuple(sorted(fold(i*j) for j in G)) for i in U})
    D=list(dict.fromkeys(fold(pow(2,i,p)) for i in range(d)))
    C=[a[0] for a in parts(H)]
    cycles=[[fold(i*j) for j in D] for i,*_ in parts(D)]
    places=parts({fold(i*j) for i in H for j in D})
    @cache
    def red(i):
        # Replace the zero exponent in any prime tensor factor.
        for q in factorint(p):
            if i%q==0:return add(red((i+a*p//q)%p) for a in range(1,q))
        return 1<<i
    tab=[red(i) for i in range(p)]
    def bits(x):
        while x:
            y=x&-x
            yield y.bit_length()-1
            x^=y
    def normalize(x):return add(tab[i] for i in bits(x))
    mask=(1<<p)-1
    one=red(0)
    eta=lambda i:red(i%p)^red(-i%p)
    def mul(x,y):
        return normalize(add((y<<j&mask)^(y>>(p-j)) for j in bits(x)))
    def shift(x,a):return sum(1<<(i*a%p) for i in bits(x))
    def proj(x):
        for part in orbitbits:
            if (x&part).bit_count()%4:x^=part
        return x
    orbitbits=[sum(eta(i) for i in r) for r in parts(H)]
    def art(x):
        z=0
        for r in cycles:
            b=0
            for j in r:
                b^=x>>j&1
                if b:z^=eta(j)
            if b:return None
        assert z^shift(z,2)==x
        return z
    @cache
    def s(i):return add(tab[j*i%p] for j in range(1,p,2))
    def matrix(J):
        piv={}
        for a in range(1,p,2):
            if gcd(a,p)!=1:continue
            v=s(a)^s(1)
            w=sum((a*j//p%2)<<j for j in U)
            for j in J:
                if j==1:continue
                x=v^shift(v,j)
                y=w^sum(((w>>fold(i*j))&1)<<i for i in U)
                while x:
                    l=x&-x
                    if l not in piv:
                        piv[l]=x,y
                        break
                    b,c=piv[l]
                    x^=b;y^=c
                else:assert not y
        return piv
    extra={741,763,777,793,813,815,897,905,995}
    if p in extra:
        J={fold(a*pow(k,b,p)) for a in H for b in range(d)}
        assert len(J)%2 and len(matrix([1,g,k]))==d-d//len(J)
    piv=matrix([1,g])
    assert len(piv)==d-d//h
    def sign(x):
        w=0
        while x:
            a,b=piv[x&-x]
            x^=a;w^=b
        return w
    word=sign(proj(eta(2)))
    for i in [0]+U:
        assert word!=sum((sum(fold(a*j)<=i for a in H[1:])%2)<<j for j in U)
    T=H+[fold(k*i) for i in H]
    def run(c):
        def root(i):
            if c is None:return eta(i)
            z=s(i)^s((3 if c%2 else 2)*i%p)
            assert mul(z,eta(i)^(one if c%2 else 0))==one
            return z
        A=[root(i) for i in T]
        S=add(A)
        def denom(i):
            if c in (None,2,-2):return 0
            z=root(i)
            return z if c==-1 else z^shift(z,2)
        def pair(i,j):
            return 0 if i==j else s((i+j)%p)^s((i-j)%p)^denom(i)^denom(j)
        def order(i):
            def key(j):
                t=fold(i*T[j])
                if c is None:return -t
                return (int(c==-2 or c==-1 and 3*t<p or c==1 and 6*t<p),t)
            o=sorted(range(2*h),key=key)
            return list(zip(o[::2],o[1::2]))
        pairs=[(i,a,b) for i in C for a,b in order(i)]
        def mismatch(x,y):
            arr=[shift(v,j) for v in [x,y] for j in H]
            out=[]
            for i in (0,h):
                z=arr[i]^add(mul(pair(T[i],j),shift(arr[i]^u,2)) for j,u in zip(T,arr))
                w=sign(proj(z))
                out.extend([sum(((w>>fold(i*b))&1)<<i for i in C) for b in H])
            return sum(((out[a]^out[b])>>i&1)<<j for j,(i,a,b) in enumerate(pairs))
        piv2={}
        def elim(x,insert=False):
            while x:
                b=x.bit_length()
                if b not in piv2:
                    if insert:piv2[b]=x
                    break
                x^=piv2[b]
            return x
        for cycle in cycles:
            x=proj(sum(eta(i) for i in cycle))
            if x:elim(mismatch(x,0),True);elim(mismatch(0,x),True)
        r=len(piv2)
        assert r==2*(len(cycles)-len(places))
        def elementary(i):
            v=[one]+[0]*4
            for j,t in enumerate(A):
                if j==i:continue
                for l in range(4,0,-1):v[l]^=mul(v[l-1],t)
            return v
        E=[elementary(i) for i in (0,h)]
        def test(y,second=False):
            x=[]
            for v in E:
                z=art(proj(mul(y,v[2])^(v[4] if second else 0)))
                if z is None:return 'trace'
                x.append(proj(z))
            a=mismatch(*x)
            return a.bit_count() if elim(a) else 0
        deep=test(one)
        if not deep:
            assert S==one and c in (2,-2)
            delta=elementary(-1)[2]^(one if (1+c*(c+1)//2)%2 else 0)
            w=test(delta,True)
            assert w
            deep='second/'+str(w)
        for a in places:elim(mismatch(0,sum(eta(i) for i in a)),True)
        assert len(piv2)==2*len(cycles)-len(places)-1 and not mismatch(0,one)
        shallow='-'
        if c not in (2,-2):
            b=art(S)
            if b is None:shallow='AS'
            else:
                # Odd averaging takes an arbitrary solution to an H-fixed one.
                b^=proj(b)
                v=one
                for _ in D[1:]:v=shift(mul(v,S),2)
                u=mul(b,v)^one^mul(S,v)
                assert mul(S,shift(u,2))^u==one
                shallow=test(shift(u,2))
                assert shallow
        return r,len(piv2),deep,shallow
    return [run(c) for c in (None,2,-2,1,-1)]

if __name__=='__main__':
    assert __debug__
    for line in Path(__file__).with_name('inertia-orbits.txt').read_text().splitlines():
        p,h,k,g,j,r,expected=line.split(maxsplit=6)
        out=check(*map(int,[p,h,k,g]))
        ref=ast.literal_eval('['+expected.replace(') (','),(')+']')
        # The absolute mismatch count can depend on the choice of
        # shallow Artin-Schreier solution. Both checks reduce modulo masks.
        assert len(ref)==len(out)==5
        for x,y in zip(out,ref):
            assert x[:3]==y[:3] and (x[3]==y[3] or
                isinstance(x[3],int) and isinstance(y[3],int) and min(x[3],y[3])>0),(p,x,y)
        print(p,'passed',len(out),'centers, shallow',[x[3] for x in out],flush=True)
