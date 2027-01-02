"""Second computation directly in F_(p^21). Python 3.10+, SymPy and NumPy."""
import warnings
from math import gcd
from itertools import product
import numpy as np
import sympy as sp
from sympy.utilities.exceptions import SymPyDeprecationWarning

def field(p):
    x=sp.Symbol('x')
    with warnings.catch_warnings():
        warnings.simplefilter("ignore",SymPyDeprecationWarning)
        f=sp.Poly(sp.cyclotomic_poly(43,x),x,modulus=p).factor_list()[1][0][0]
    assert f.is_irreducible and f.degree()==21
    mod=np.array(list(map(int,reversed(f.all_coeffs()))))
    reduction=np.zeros((41,21),dtype='int64')
    reduction[:21]=np.eye(21,dtype='int64')
    for i in range(21,41):
        reduction[i]=(-mod[:21]@reduction[i-21:i])%p
    def mul(x,y):
        return np.convolve(x,y)@reduction%p
    one,z=reduction[0],reduction[1]
    def power(x,j):
        r=one
        while j:
            if j%2:r=mul(r,x)
            x=mul(x,x)
            j//=2
        return r
    for i in range(1,p):
        w=power(z+i*one,(p**21-1)//29)
        if not np.array_equal(w,one):break
    root=next(i for i in range(2,p) if pow(i,7,p)==1)
    a=mul(z,w)*root%p
    assert np.array_equal(power(a,8729),one)
    for q in (7,29,43):assert not np.array_equal(power(a,8729//q),one)
    return a,one,mul,root

def check(p):
    n=8729
    a,one,mul,root=field(p)
    powers=[one]
    for i in range(1,n):powers.append(mul(a,powers[-1]))
    keys=list(product(range(3),range(4),range(2)))
    # Compute the minimal polynomials from individual Frobenius orbits.
    D={k:[1] for k in keys}
    remaining={i for i in range(n) if gcd(i,n)==1 and i%7 in (1,2,4)}
    while remaining:
        i=min(remaining)
        key=((1,2,4).index(i%7),int(sp.discrete_log(29,i%29,2))%4,
             int(pow(i,21,43)!=1))
        poly=[one]
        for _ in range(21):
            remaining.remove(i)
            t=(powers[i]+powers[-i])%p
            poly=[one]+[((poly[j+1] if j+1<len(poly) else 0)-mul(t,u))%p
                        for j,u in enumerate(poly)]
            i=i*p%n
        assert all(not v[1:].any() for v in poly)
        D[key]=np.convolve(D[key],[int(v[0]) for v in poly])%p
    assert all(len(v)==148 for v in D.values())
    def raw(x):
        def bit(k):
            v=0
            for c in D[k]:v=(v*x+int(c))%p
            assert v
            return int(pow(v,p//2,p)!=1)
        return {k:(0 if x is None else bit(k)) for k in keys}
    codes={x:raw(x) for x in [None]+list(range(p))}
    if p==197:
        # Generate the orbit by every allowed exponent and enumerate the
        # whole span of pair differences as sets of triples.
        for x in range(197):
            u,v=2,x
            Z=set()
            for j in range(1,199):
                if pow(j,2,196) in (1,195) or pow(j,6,198) in (1,197):
                    m=196 if pow(j,2,196) in (1,195) else 198
                    if (m==196 and pow((x*x-4)%p,98,p)!=196) or (m==198 and pow((x*x-4)%p,98,p)!=1):
                        Z.add(v)
                u,v=v,(v*x-u)%p
            def projected(b):
                return frozenset((i,j,k) for i,j,k in keys
                    if codes[b][(i+1)%3,j,k]!=codes[b][(i+2)%3,j,k])
            span={frozenset()}
            for y in Z:
                span|={w^projected(y)^projected(x) for w in span}
            for w in span:
                if any(((i,j,1-k) not in w) for i,j,k in w):continue
                if any(sum((i,b,k) in w for b in range(4))%2 for i,j,k in w):continue
                assert not w
        print("All 197 trace spans checked by enumeration")
    def character(i):
        t=(pow(root,2**i,p)+pow(root,-2**i,p))%p
        return int(pow(281-236*t+12*t*t,p//2,p)!=1)
    chi=tuple(character(i) for i in range(3))
    assert sum(chi)==2
    for c in (None,-1,1):
        good=[]
        for x,bits in codes.items():
            u={k:v^codes[p-1 if c==-1 else c][k] for k,v in bits.items()}
            Y={(i,j,k):u[(i+1)%3,j,k]^u[(i+2)%3,j,k] for i,j,k in keys}
            if any(Y[i,j,0]!=Y[i,j,1] for i,j,k in keys):continue
            if any(sum(Y[i,b,k] for b in range(4))%2 for i,j,k in keys):continue
            if not any(Y.values()):
                good.append((x,'zero'))
                continue
            Z={(i,j,k):Y[i,j,k]^Y[i,(j+2)%4,k] for i,j,k in keys}
            matches=[r for r in range(3) if all(Z[i,j,k]==chi[(i-r)%3] for i,j,k in keys)]
            good.append((x,matches))
        print(p,c,good)
        if c==-1:assert good==[(p-1,'zero')]
        if c==1:assert good==[(1,'zero'),(102,[0]) if p==197 else (205,[1])]
        if c is None and p==239:assert good==[(None,'zero'),(2,'zero'),(237,'zero')]

def signs():
    # Exact sign by least residue. Compute the trace using the inverse of
    # (1+eta_a) in characteristic two for L(1+eta_a).
    n=8729
    U=np.array([i for i in range(1,n//2+1) if gcd(i,n)==1])
    rows=[]
    for a in U:
        j=U*a%n
        b=((3*j>n)&(3*j<2*n))
        rows.append(np.r_[0,np.cumsum(b)%2])
    R=np.array(rows,dtype=np.uint8)
    assert not R[:,-1].any()
    for h in (0,sum(6*U<n),sum(3*U<n)):
        good=np.flatnonzero((R==R[:,[h]]).all(axis=0)).tolist()
        assert good==([0,len(U)] if h==0 else [h])
        print("cut",h,good)
    # Invert the trinomial directly with binary polynomial Euclid.
    # Use Phi_n rather than x^n-1, which also contains third roots when 3 divides n.
    x=sp.Symbol("x")
    M=sum((int(c)%2)<<i for i,c in enumerate(reversed(sp.Poly(sp.cyclotomic_poly(n,x),x).all_coeffs())))
    def invert(b):
        a,u,v=M,0,1
        while b!=1:
            assert b
            if a.bit_length()<b.bit_length():a,b,u,v=b,a,v,u
            j=a.bit_length()-b.bit_length()
            a,u=a^(b<<j),u^(v<<j)
        return v
    good=set(range(len(U)+1))
    for j in range(6):
        i=int(U[j])
        v=invert((1<<(2*i))^(1<<i)^1)<<(i+2)
        bit=sum(gcd(k,n)==1 for k in range(v.bit_length()) if v>>k&1)%2
        good.intersection_update(np.flatnonzero(R[j]==bit))
    assert not good
    print("Q = 2 mod 4: no cuts")
if __name__=='__main__':
    assert __debug__
    for p in (197,239):check(p)
    signs()
