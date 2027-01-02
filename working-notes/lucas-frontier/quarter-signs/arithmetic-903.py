"""Exact odd-field signatures and local character tests for N = 3*7*43.
Python 3.10+, SymPy and enabled assertions. No class group oracle.
"""
from math import gcd, prod
from sympy import Poly, cyclotomic_poly, factorint, symbols


def rank(rows):
    basis={}
    for x in rows:
        while x:
            j=x.bit_length()
            if j not in basis:
                basis[j]=x
                break
            x^=basis[j]
    return len(basis)


def field(f,d,weights):
    pp=sorted(factorint(f))
    assert len(pp)==len(weights) and prod(pp)==f
    logs=[{pow(3,i,p):i for i in range(p-1)} for p in pp]
    assert all(len(B)==p-1 and (p-1)*w%d==0 and w%d for p,w,B in zip(pp,weights,logs))
    def tag(i):
        return sum(w*B[i%p] for p,w,B in zip(pp,weights,logs))%d
    U=[i for i in range(1,f//2+1) if gcd(i,f)==1]
    assert tag(-1)==0 and set(map(tag,U))==set(range(d))
    return tag,[[i for i in U if tag(i)==j] for j in range(d)]


def signs(f,d,weights):
    tag,cosets=field(f,d,weights)
    a=next(i for i in range(1,2*f,2) if gcd(i,f)==1 and tag(i)==1)
    v=[sum(a*i//f for i in row)%2 for row in cosets]
    dim=d
    for p in factorint(d):
        v=[v[i]^v[(i+d//p)%d] for i in range(d)]
        dim=dim//p*(p-1)
    r=rank(sum(v[(i+j)%d]<<i for i in range(d)) for j in range(d))
    assert r==dim
    print(f,d,weights,'multiplier',a,'primitive signature rank',r)
    return r


def residues(f,d,weights,a,q):
    tag,cosets=field(f,d,weights)
    assert tag(q)==0 and a%2 and gcd(a,f)==1
    z=symbols('z')
    F=Poly(cyclotomic_poly(f,z),z,modulus=q)
    one=Poly(1,z,modulus=q)
    def mul(u,v):return (u*v)%F
    mon=[Poly(z**i,z,modulus=q) for i in range(f)]
    bits=[]
    for row in cosets:
        u=one
        for i in row:
            u=mul(u,sum((mon[i*j%f] for j in range(-(a//2),a//2+1)),one-one))
        w=one
        for _ in range(q//2):w=mul(w,u)
        assert mul(w,w)==one
        bits.append(w)
    # Products of Galois differences generate the moving residue characters.
    span={one}
    for u,v in zip(bits,bits[1:]+bits[:1]):
        x=mul(u,v)
        span|={mul(x,w) for w in span}
    r=len(span).bit_length()-1
    assert 2**r==len(span)
    print(q,'residue characteristic, field',f,d,weights,'multiplier',a,'moving rank',r,'of',d-1)
    return r


def subgroups():
    n=903
    U=[i for i in range(1,n//2+1) if gcd(i,n)==1]
    fold=lambda i:min(i%n,-i%n)
    J={i for i in U if fold(i**3)==1}
    H={i for i in U if fold(i**7)==1}
    assert len(J)==9 and len(H)==7 and len(U)==252
    assert 209 in J and 130 in J and 79 in J and 64 in H
    assert {fold(209**i*130**j) for i in range(3) for j in range(3)}==J
    # The maximal odd field is the compositum of the two real prime fields.
    def image(i):
        return (min(i%7,-i%7),min(i%43,-i%43))
    V=set(map(image,U))
    assert len(V)==63
    for q,expected in [(3,3),(7,7),(43,3)]:
        # In the two real components use inertia at q and powers of q elsewhere.
        D={image(i) for i in U if any(
            all(p==q or i%p in (pow(q,j,p),-pow(q,j,p)%p) for p in (7,43))
            for j in range(21))}
        assert len(V)//len(D)==expected
        assert (set(map(image,J))<=D)==(q==7)
        assert (set(map(image,H))<=D)==(q!=7)
        print('places in degree 63 above',q,expected)
    assert H<={fold(pow(2,j,n)) for j in range(len(U))}


if __name__=='__main__':
    assert __debug__
    subgroups()
    rows=[(7,3,[1]),(43,3,[1]),(301,3,[1,1]),(301,3,[1,2]),
          (43,7,[1]),(43,21,[1]),(301,21,[7,1]),(301,21,[14,1]),(301,21,[7,3])]
    assert sum(signs(*row) for row in rows)==62
    assert residues(301,3,[1,2],5,3)==2
    assert residues(7,3,[1],3,43)==2
    assert residues(43,7,[1],3,7)==3
