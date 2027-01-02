"""Upper bound on the rational rank from units and local Kummer tests."""

def rank(vs):
    b={}
    for a in vs:
        while a and (j:=a.bit_length()) in b:a^=b[j]
        if a:b[a.bit_length()]=a
    return len(b)

def datum(p):
    d=p//2
    # in B in eta_1,...,eta_d basis
    one=(1<<d)-1
    # 1/(1+zeta^j) = sum_{k odd<p} zeta^(kj)
    def s(j):
        return sum(1<<(k*j%p-1) for k in range(1,p,2) if k*j%p<=d)
    units=[(one,one)]
    for j in range(3,p,2):
        sign=sum((j*i//p%2)<<(i-1) for i in range(1,d+1))
        units.append((s(1)^s(j),sign))
    assert all(((a&b).bit_count()+(c&e).bit_count())%2==0 for a,c in units for b,e in units)
    return units

from infinity36 import curve
from sympy.polys.galoistools import gf_irreducible_p
from sympy import ZZ

def reduce(a,u,m):
    a=[x%m for x in a]
    k=len(u)-1
    for i in range(len(a)-1,k-1,-1):
        r=a[i]
        if r:
            for j,x in enumerate(u[:-1]):a[i-k+j]=(a[i-k+j]-r*x)%m
    return a[:k]+[0]*max(0,k-len(a))
def product(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]+=x*y
    return v
def square(a):return product(a,a)
def bits(x,k):return [x>>i&1 for i in range(k)]
def num(v):return sum((b%2)<<i for i,b in enumerate(v))
def inv(a,u):
    r=a
    for _ in range(len(u)-3):r=reduce(product(square(r),a),u,2)
    r=reduce(square(r),u,2)
    assert num(reduce(product(a,r),u,2))==1
    return r
def digit(p,U):
    d=p//2
    F=curve(p)[d%2:]
    z=[0]*(2*len(U)-1)
    z[::2]=U
    A=[(x-y)//2 for x,y in zip(z,square(U))]
    v=reduce(product(A,inv(reduce(square(U),F,2),F)),F,2)
    # turn powers of s into eta basis
    one=(1<<d)-1
    r=0
    def e(j):return 1<<(j-1) if j<=d and j else (1<<(d-1) if j else 0)
    for x in v[::-1]:
        b=one*x
        while r:
            i=(r&-r).bit_length()
            b^=e(i-1)^e(i+1)
            r^=1<<(i-1)
        r=b
    if d%2 and A[0]%2:r^=one
    return r
def sample(p,limit,proof=None):
    H=curve(p)
    d=p//2
    g=(d-1)//2
    samples=[] if d%2 else [(1<<d)-1]
    fprime=[i*x for i,x in enumerate(H)][1:]
    for k in range(1,limit+1):
        for i in range(2**k):
            u=bits(i,k)+[1]
            if not gf_irreducible_p(u[::-1],2,ZZ):continue
            f=reduce(H,u,2)
            if not num(f):continue
            y=f
            for _ in range(k-1):y=reduce(square(y),u,2)
            regular=num(reduce(fprime,u,2))!=0
            squares=[square(y)] if regular else [square([a+2*b for a,b in zip(y,bits(j,k))]) for j in range(2**k)]
            for j in range(2**k):
                U=[a+2*b for a,b in zip(u,bits(j,k+1))]
                m=4 if regular else 8
                r=reduce(H,U,m)
                if not any(reduce(w,U,m)==r for w in squares):continue
                v=digit(p,U)
                if rank(samples+[v])>len(samples):
                    assert not v.bit_count()%2 and all((v&b).bit_count()%2==0 for b in samples)
                    if proof is not None:proof.append([U,v])
                    samples.append(v)
                    if len(samples)==g+1-d%2:return samples
                if regular:break
    return samples
def bound(p,limit=6,proof=None):
    d=p//2
    g=(d-1)//2
    units=datum(p)
    assert rank([a^(b<<d) for a,b in units])==d
    samples=sample(p,limit,proof)
    # real pairing and local Hilbert symbol
    T=[]
    for l,s in units:
        a=sum((((s>>i)^(s>>(i+1)))&1)<<(i//2) for i in range(0,d,2))
        b=sum(((l&v).bit_count()%2)<<j for j,v in enumerate(samples))
        T.append(a^(b<<((d+1)//2)))
    return len(samples)-1+d%2,d-rank(T)-int(d%4==0)
if __name__=='__main__':
    for p in (31,37,41,43):print(p,(p//2-1)//2,bound(p))
