"""Pair test at composite conductor 3q, computed in the smaller real field."""
from functools import cache
from math import isqrt

def insert(tab,v,w=0):
    while v:
        i=v.bit_length()
        if i not in tab:
            tab[i]=(v,w)
            return
        x,y=tab[i]
        v ^= x
        w ^= y
    assert w==0

def check(q):
    assert q%24==17 and all(q%i for i in range(2,isqrt(q)+1))
    N=3*q
    I=range(1,q//2+1)
    d=q//2
    f=next(i for i in I if pow(2,i,q) in (1,q-1))
    r=d//f
    assert f%2==0 and f*r==d and f>=9 and r>=2
    assert len({pow(3,k,q) for k in range(q-1)})==q-1
    L=[i for i in range(1,N,3) if i%q]
    h=next(i for i in range(3,2*N,q) if i%6==1)
    signatures={}
    for j in L:
        insert(signatures,sum((h*(i*j%N)//N%2)<<k for k,i in enumerate(L)))
    insert(signatures,(1<<len(L))-1)
    assert len(signatures)==q-2
    one=(1<<q)-2
    def v(i):
        return (1<<(i%q))^(1<<(-i%q))
    def mul(x,y):
        a=0
        while y:
            j=(y&-y).bit_length()-1
            a^=(x<<j & (one+1))^(x>>(q-j))
            y&=y-1
        return a^(one+1 if a&1 else 0)
    @cache
    def s(i):
        return sum(1<<(i*j%q) for j in range(1,q,2))
    @cache
    def y(i):
        t=s(i)^s(3*i)
        assert mul(t,one^v(i))==one
        return t
    piv={}
    for j in I:
        insert(piv,y(j),sum((3*min(i*j%q,-i*j%q)>q)<<(i-1) for i in I))
    assert len(piv)==d
    def sign(z):
        g=0
        while z:
            w,t=piv[z.bit_length()]
            z ^= w
            g ^= t
        return g
    masks=[sum(v((3**i)<<k) for k in range(f)) for i in range(r)]
    assert sum(masks)==one
    def tr(z):
        return sum(((z&m).bit_count()//2%2)<<i for i,m in enumerate(masks))
    def test(j,c):
        a,b,e,g=1,-2,j,-2*j
        assert len({x*x%q for x in (a,b,e,g)})==4
        def den(i):
            if c is None or c%2==0:return 0
            return y(i)^(y(2*i) if c==1 else 0)
        def inv(i):
            if c is None:return one
            if c%2==0:return y(2*i)
            return mul(s(i)^s(2*i),y(i))
        def gram(i,k):
            t=v(i+k)^((v(i)^v(k)) if c and c%2 else 0)
            return tr(mul(t,mul(inv(i),inv(k))))
        target=gram(a,e)^gram(a,g)^gram(b,e)^gram(b,g)
        R=y(a+e)^y(b+g)^den(a)^den(b)^den(e)^den(g)
        T=y(a+g)^y(b+e)^den(a)^den(b)^den(e)^den(g)
        # Both real extensions of each embedding must have zero least.
        def ok(k):
            A,B,C,D=[min((q+3*k*x)%N,(-q-3*k*x)%N) for x in (a,b,e,g)]
            def neg(x,z):
                if c is None:return x>z
                def below(u):
                    return {-2:False,2:True,1:6*u>N,-1:3*u>N}[c]
                return (x<z)^below(x)^below(z)
            return (neg(A,C)==neg(B,D)) and (neg(A,D)==neg(B,C))
        J=sum((ok(k) and ok(-k))<<(k-1) for k in I)
        assert J & (sign(R)|sign(T)) == 0
        mat={}
        for t in (R^T,R):
            for m in masks[:-1]:
                insert(mat,J&sign(mul(m,t)))
        return target,J.bit_count(),len(mat)
    print('q f r signature rank',q,f,r,len(signatures),flush=True)
    for c in (None,1,-1,2,-2):
        for j in (4,-4,3,-3,5,-5,6,-6,7,-7,8,-8,9,-9):
            target,n,k=test(j,c)
            if target and k==2*r-2:
                print('center j target observations rank',c,j,target,n,k,flush=True)
                break
        else:raise AssertionError(c)

if __name__=='__main__':
    assert __debug__
    for q in (1601,1889):
        check(q)
