"""Exact orbit count by signed subsets. Python 3.10+, SymPy 1.14.
Run python3 label-orbits.py [last_n [last_direct_n]] (defaults 30,13).
"""
import sys
from math import gcd, comb
from sympy import Poly, QQ, cyclotomic_poly, isprime, primitive_root, symbols

x, y = symbols("x y")

def real_field(n):
    # z^(-d) Phi_n(z) written in t=z+1/z.
    f = Poly(cyclotomic_poly(n,x),x)
    d = f.degree()//2
    a, b, v = Poly(2,x), Poly(x,x), Poly(f.nth(d),x)
    for j in range(1,d+1):
        v += b*f.nth(d+j)
        a,b = b,x*b-a
    return QQ.alg_field_from_poly(v)

def positions(n, t, one):
    a,b = 2*one,t
    for _ in range(1,(n+1)//2):
        yield (b+6*one)/(b+2*one)
        a,b = b,t*b-a
    if n%2==0:
        yield (n//2)*one

def possible(n):
    # Split-prime quadratic characters give necessary linear equations only.
    basis = [1<<j for j in range(n//2)]
    for k in range(1,100):
        l = n*k+1
        if not isprime(l) or l==2:
            continue
        z = pow(int(primitive_root(l)),k,l)
        bits = 0
        for i in range(1,(n+1)//2):
            a = pow(z,i,l)+pow(z,-i,l)
            b = (a+6)*(a+2)%l
            if not b:
                break
            if pow(b,(l-1)//2,l)!=1:
                bits |= 1<<(i-1)
        else:
            if n%2==0 and pow(n//2,(l-1)//2,l)!=1:
                bits |= 1<<(n//2-1)
            # All embeddings above the same split prime give valid equations.
            for u in range(1,n//2+1):
                if gcd(u,n)!=1:
                    continue
                row = sum(1<<(min(i*u%n,-i*u%n)-1) for i in range(1,n//2+1)
                          if (bits>>(i-1))&1)
                pivot = next((w for w in basis if (w&row).bit_count()%2),0)
                if pivot:
                    basis.remove(pivot)
                    basis = [w^pivot if (w&row).bit_count()%2 else w for w in basis]
            if not basis:
                break
    span = [0]
    for w in basis:
        span.extend([v^w for v in span])
    return span[1:]

def orbits(n):
    if n==2:
        return 1,2
    masks = possible(n)
    if not masks:
        return 0,1
    K = real_field(n)
    b = list(positions(n,K.unit,K.one))
    G = [u for u in range(1,n//2+1) if gcd(u,n)==1]
    t = [2*K.one,K.unit]
    for _ in range(2,max(G)+1):
        t.append(t[1]*t[-1]-t[-2])
    def perm(w,u):
        return sum(1<<(min(i*u%n,-i*u%n)-1) for i in range(1,len(b)+1)
                   if (w>>(i-1))&1)
    def apply(root,u):
        value = K.zero
        for coef in root.to_list():
            value = value*t[u]+K.convert(coef)
        return value
    relations = {}
    size, count = 1,1
    for w in masks:
        images = [perm(w,u) for u in G]
        if min(images)!=w:
            continue
        prod = K.one
        for i,v in enumerate(b):
            if w>>i&1:
                prod *= v
        poly = Poly.from_list([K.one,K.zero,-prod],gens=y,domain=K)
        factor = poly.factor_list()[1][0][0]
        if factor.degree()!=1:
            continue
        root = -factor.rep.to_list()[-1]
        assert root*root==prod
        size += len(set(images))
        for u,image in zip(G,images):
            relations[image] = apply(root,u)
        if all(apply(root,u)==root for u,image in zip(G,images) if image==w):
            count += 1
    assert size&(size-1)==0
    assert len(relations)==size-1
    # Independent group calculation on the quotient. Check the faster criterion.
    odd_fixed = rational_ok = True
    kernel = 0
    for u in G:
        v = u
        for _ in range(len(G).bit_length()):
            v = (v*v)%n
        if any(perm(w,v)!=w for w in relations):
            odd_fixed = False
        if all(perm(w,u)==w and apply(root,u)==root for w,root in relations.items()):
            kernel += 1
    for w,root in relations.items():
        if all(perm(w,u)==w and apply(root,u)==root for u in G):
            rational_ok = False
    if odd_fixed and rational_ok:
        assert count*len(G)==size*kernel
    else:
        assert count>1
    return size.bit_length()-1,count

def direct(n):
    # Reconstruct the polynomial over Q by Newton sums and factor it.
    h, D = (n-1)//2, 1<<(n//2)
    V = Poly(sum((-1)**i*comb(n-1-i,i)*x**(h-i) for i in range(h+1)),x)
    a,b = Poly(2,x),Poly(1,x)
    coeff, sums = [1],[0]
    for j in range(1,D+1):
        s = 0 if n%2==0 and j%2 else (2-n%2)*(V.resultant(b) if h else 1)
        sums.append(s)
        val = -sum(sums[i]*coeff[j-i] for i in range(1,j+1))
        assert val%j==0
        coeff.append(val//j)
        a,b = b,((x*b if j%2 else b)+a).rem(V)
    return [(f.degree(),e) for f,e in Poly.from_list(coeff,gens=x).factor_list()[1]]

if __name__=="__main__":
    last = int(sys.argv[1]) if len(sys.argv)>1 else 30
    check = int(sys.argv[2]) if len(sys.argv)>2 else 13
    print("n dimension orbits direct (degree,multiplicity)")
    for n in range(2,last+1):
        d,c = orbits(n)
        factors = direct(n) if n<=check else None
        print(n,d,c,factors or "-",flush=True)
        if factors:
            assert (c==1)==(factors==[(1<<(n//2),1)])
            if n%14 and n%30:
                assert len(factors)==c and all(e==1 for _,e in factors)
