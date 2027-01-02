"""One-place prime degree comparisons. Independent local check via the trace basis."""
from functools import reduce,cache
from operator import xor
from math import isqrt


def check(p,r,offset):
    h=(p//2)//r
    d=p//2
    assert p==2*r*h+1 and h%2 and all(p%i for i in range(2,isqrt(p)+1))
    fold=lambda i:min(i%p,-i%p)
    F=[fold(pow(2,i,p)) for i in range(d)]
    assert len(set(F))==d
    total=(1<<p)-1
    one=total-1
    eta=lambda i:(1<<(i%p))^(1<<(-i%p))
    vec=[eta(i) for i in F]
    add=lambda items:reduce(xor,items,0)
    def mul(x,y):
        v=0
        while y:
            a=y&-y
            y^=a
            k=a.bit_length()-1
            v^=(x<<k&total)^(x>>(p-k))
        return v^(total if v&1 else 0)
    def frob(x,k=1):
        return add(vec[(i+k)%d] for i,t in enumerate(F) if x>>t&1)
    def proj(x):
        # Sum over the order h subgroup using r coefficient parities.
        for j in range(r):
            orbit=sum(vec[j::r])
            if (orbit&x).bit_count()//2%2:
                x^=orbit
        return x
    def artin(x):
        z=0
        b=0
        for i,t in enumerate(F):
            b ^= x>>t&1
            if b:z^=vec[i]
        assert not b and frob(z)^z==x
        return z
    @cache
    def s(i):
        return sum(1<<(j*i%p) for j in range(1,p,2))
    # The circular ratios E_i / sigma_(2^r)(E_i).
    piv={}
    for a in range(1,p,2):
        x=s(a)^s(1)
        x^=frob(x,r)
        w=sum(((a*j//p ^ a*fold(2**r*j)//p)&1)<<j for j in F)
        while x:
            k=x&-x
            if k not in piv:
                piv[k]=x,w
                break
            u,v=piv[k]
            x^=u
            w^=v
        else:assert not w
    assert len(piv)==d-r
    def sign(x):
        w=0
        while x:
            u,v=piv[x&-x]
            x^=u
            w^=v
        return w
    T=F[::r]+F[offset::r]
    def run(c):
        def root(i):
            if c is None:return eta(i)
            a=s(i)^s((2 if c%2==0 else 3)*i%p)
            assert mul(a,eta(i)^(one if c%2 else 0))==one
            return a
        def denom(i):
            if c in (None,2,-2):return 0
            z=root(i)
            return z if c==-1 else z^frob(z)
        A=[root(i) for i in T]
        S=add(A)
        # direct elementary symmetric coefficients
        E=[one]+[0]*4
        for x in A:
            for j in (4,3,2,1):E[j]^=mul(x,E[j-1])
        def pair(i,j):
            if i==j:return 0
            return s((i+j)%p)^s((i-j)%p)^denom(i)^denom(j)
        def ordered(i):
            def order(a):
                t=fold(a*i)
                if c is None:return -t
                return (int(c==-2 or c==-1 and 3*t<p or c==1 and 6*t<p),t)
            return sorted(range(len(T)),key=lambda j:order(T[j]))
        perms=[ordered(i) for i in F[:r]]
        def test(y,second=False):
            C=[]
            for i in (0,h):
                a=A[i]
                e2=E[2]^mul(a,S^a)
                v=mul(y,e2)
                if second:v^=E[4]^mul(a,E[3]^mul(a,e2))
                z=proj(artin(proj(v)))
                C.extend(frob(z,r*j) for j in range(h))
            words=[]
            for i in (0,h):
                z=C[i]^add(mul(pair(T[i],t),frob(C[i]^u)) for t,u in zip(T,C))
                w=sign(proj(z))
                words.extend(sum(((w>>fold(t*j))&1)<<j for j in F[:r])
                             for t in F[::r])
            return sum((words[a]^words[b])>>j&1 for j,o in zip(F[:r],perms)
                       for a,b in zip(o[::2],o[1::2]))
        deep=test(one)
        if not deep:
            assert S==one if p==941 else (not S and c in (-2,2))
            # delta(sum a_i)=sum delta(a_i)+e_2
            change=0
            if c in (-1,1):
                change=add(mul(eta(i),frob(root(i),2)) for i in T)
                if c==-1:change^=frob(S,2)
            elif c is not None and (1+c*(c+1)//2)%2:change=frob(S,2)
            z=test(E[2]^change,True)
            assert z
            deep='second/'+str(z)
        shallow='-'
        if c not in (2,-2):
            if S.bit_count()//2%2:shallow='AS'
            else:
                z=artin(S)
                u=next(x for x in (sum(sum(vec[i::r]) for i in range(r) if m>>i&1)
                       for m in range(2**r)) if mul(S,frob(x))^x==one)
                shallow=test(frob(u))
                assert shallow
        print(p,'rank',len(piv),'center',c,'deep',deep,'shallow',shallow,flush=True)
    for c in (None,1,-1,2,-2):run(c)

if __name__=='__main__':
    assert __debug__
    check(827,7,1)
    check(941,10,5)
