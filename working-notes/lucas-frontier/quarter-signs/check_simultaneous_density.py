"""Finite algebra and floor checks for simultaneous-density.md. No statistical assumptions."""
from itertools import product, combinations
from math import gcd, isqrt, prod

def multiply(f,g,heights):
    out=set()
    for a in f:
        for b in g:
            t=tuple(u+v for u,v in zip(a,b))
            if all(u<h for u,h in zip(t,heights)):out.symmetric_difference_update([t])
    return out

def power2(f,d,heights):
    assert d>0 and d&(d-1)==0
    return {tuple(d*i for i in a) for a in f if all(d*i<h for i,h in zip(a,heights))}

def linear(bits):
    return {tuple(int(i==j) for i in range(len(bits))) for j,v in enumerate(bits) if v}

def annihilators(heights):
    polys={}
    for a in product(*(range(h) for h in heights)):
        polys.setdefault(sum(a),[]).append(a)
    forms=[linear(v) for v in product((0,1),repeat=len(heights))]
    count=0
    for d,terms in polys.items():
        for mask in range(1,1<<len(terms)):
            f={a for i,a in enumerate(terms) if mask>>i&1}
            num=sum(not multiply(f,l,heights) for l in forms)
            r=num.bit_length()-1
            assert num==1<<r and d>=sum(h-1 for h in sorted(heights)[:r])
            count+=1
    return count

def prime(n):
    return n>=2 and all(n%k for k in range(2,isqrt(n)+1))

def bit(a,p):return int(pow(a,(p-1)//2,p)==p-1)
def length(p):return ((p-1)&-(p-1))//2

def tree(ps):
    # Nonsquare at vertex 0 only.
    edges=[(i,j) for i,j in combinations(range(len(ps)),2) if bit(ps[i],ps[j])]
    H=set()
    for T in combinations(edges,len(ps)-1):
        seen={0}
        for _ in ps:
            for i,j in T:
                if i in seen or j in seen:seen.update((i,j))
        if len(seen)!=len(ps):continue
        H.symmetric_difference_update([tuple(sum(i in e for e in T)-int(i!=0) for i in range(len(ps)))])
    return H

def check(ps,U,V,promote=False):
    assert all(prime(p) and p%8==1 for p in ps)
    h=[length(p) for p in ps]
    g=[v//16 for v in h]
    l=lambda a:linear([bit(a,p) for p in ps])
    H=tree(ps)
    P=H
    for a in U:P=multiply(P,l(a),g)
    assert P
    root=ps if not promote else ps+[97]
    if promote:
        assert 97 in U and all(pow(2,(p-1)//4,p)==1 for p in ps)
        assert pow(2,24,97)==96 and length(97)==16
        assert {v[:-1] for v in tree(root) if v[-1]==0}==multiply(H,l(97),h)
    L=[length(p) for p in root]
    C=power2(linear([int(pow(2,(p-1)//4,p)!=1) for p in root]),8,L)
    assert C
    candidate=multiply(C,power2(tree(root),2,L),L)
    for a in U+V:
        if a not in root:
            candidate=multiply(candidate,linear([bit(a,p) for p in root]),L)
    assert candidate
    P16=power2(P,16,h)
    if not promote:P16=multiply(P16,C,h)
    for a in V:P16=multiply(P16,l(a),h)
    assert any(sum(i%2 for i in a)==len(V) for a in P16)

def floor_tests():
    p,q=257,449
    m=p*q
    js=[j for j in range(m//4+1,m//2+1) if gcd(j,m)==1]
    shifts=[1]
    for a in (3,5,7,19):shifts.extend([a*t for t in shifts])
    for t in (2,4,8):
        # T_m(2x,m+2) equals the autocorrelation of the quarter sign.
        # Check the original floors at the detecting input as well.
        def autoc(x):return sum(m<4*((s*x*j)%m)<3*m for s in shifts for j in js)%2
        x=next(x for x in range(1,100) if autoc(x)!=autoc(t*x))
        raw=sum(2*x*j*s*(m+2)//m-2*x*j*s//m for s in shifts+[t*a for a in shifts] for j in js)
        assert raw%2
        print("Level",m,"t",t,"argument",2*x,"unit",m+2)

if __name__=='__main__':
    assert __debug__
    print("Homogeneous elements checked",sum(annihilators(h) for h in ((2,4,4),(8,2,4),(2,2,2,2))))
    check([257,449],[7,19],[3,5])
    check([257,577],[97],[3,5],True)
    print("Tree, promotion and exponent separation passed")
    floor_tests()
