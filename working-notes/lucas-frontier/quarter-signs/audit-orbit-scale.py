"""Audit coset scaling, binary support, and direct recurrence instances.
No assumptions about global class groups are tested here.
"""
from math import isqrt, comb, gcd
from itertools import product

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def fold(p,a):
    return min(a%p, -a%p)

def coset(p,idx):
    assert prime(p)
    h=len(idx)
    d=p//2
    assert d%h==0
    root=pow(idx[0],-1,p)
    orbit={fold(p,a*root) for a in idx}
    assert len(orbit)==h and 1 in orbit
    assert all(fold(p,a*b) in orbit for a,b in product(orbit,repeat=2))
    assert 8*h*max(idx)<p-1
    if p!=1021:assert d//(d&-d)==h

def radius_tests():
    rows=[(65537,[1]),(1021,[11,25,36])]
    for j in [6,9,15]:
        z=2**j
        rows.append((3*z*z+1,[z-1,z+1,2*z]))
    for p,idx in rows:
        coset(p,idx)
        print('p',p,'representatives',idx,'8 h A',8*len(idx)*max(idx))
    count=0
    for h in range(1,14):
        for r in range(0,11):
            c=h*(r+7)+3
            for w in [1,2,3,17,1021,2**100]:
                assert h*(3+w*(c+r+2))<(h+1)*(c*w-2)
                count+=1
    return count

def box_tests():
    from sympy import cyclotomic_poly, symbols, Poly, primitive_root, totient
    X=symbols('X')
    cases=0
    for p in range(17,500):
        if not prime(p):continue
        for h in (1,3,5,7,9,15,21):
            if (p-1)%h:continue
            m=int(totient(h))
            poly=Poly(cyclotomic_poly(h,X),X)
            g=pow(int(primitive_root(p)),(p-1)//h,p)
            v=[pow(g,i,p) for i in range(m)]
            D=1
            while (D+1)**m<p:D+=1
            seen={}
            for a in range(p):
                key=tuple(D*(a*b%p)//p for b in v)
                if key in seen:
                    diff=a-seen[key]
                    break
                seen[key]=a
            else: raise AssertionError("No collision")
            assert all(D*fold(p,diff*b)<p for b in v)
            for i in range(h):
                coeff=Poly(X**i,X).rem(poly)
                C=sum(abs(int(t)) for t in coeff.all_coeffs())
                assert 0<C<=2**(h*h)
                assert (int(coeff.eval(g))-pow(g,i,p))%p==0
                assert D*fold(p,diff*pow(g,i,p))<C*p
            cases+=1
    return cases

def mul(a,b,mod):
    result={}
    for i,x in a.items():
        for j,y in b.items():
            result[i+j]=(result.get(i+j,0)+x*y)%mod
    return {k:v for k,v in result.items() if v}

def scaled_branch(P,Q,idx,s):
    h=len(idx)
    c=(Q&-Q).bit_length()-1
    m=(2*(P*P+4*abs(Q))**h).bit_length()-1
    mod=2**(m+1)
    D=(m-1)//(c-2)
    assert h<=D<=h
    # Construct one root of the square polynomial from the truncated
    # binomial series and check the identity on Laurent coefficients.
    u=(-Q//4)*pow(P*P,-1,mod)%mod
    jet=[{0:1}]+[{} for _ in range(D)]
    W={0:1}
    for i in list(idx)+[2*j for j in idx]:
        V={0:2,i:s,-i:s}
        W=mul(W,{0:P*P-2*Q,i:-s*Q,-i:-s*Q},mod)
        powers=[{0:1}]
        for j in range(D):
            powers.append(mul(powers[-1],V,mod))
        new=[{} for _ in range(D+1)]
        for a in range(D+1):
            for b in range(D+1-a):
                weight=1 if b==0 else (-1)**(b-1)*2*comb(2*b-2,b-1)//b
                for r,z in mul(jet[a],powers[b],mod).items():
                    new[a+b][r]=(new[a+b].get(r,0)+weight*z)%mod
        jet=new
    Y={}
    for j,row in enumerate(jet):
        for k,v in row.items():
            Y[k]=(Y.get(k,0)+v*pow(u,j,mod)*pow(P,2*h,mod))%mod
    assert max(map(abs,Y))<=2*max(idx)*D
    assert mul(Y,Y,mod)==W
    assert all(v%4==(k==0) for k,v in Y.items())

def lucas(P,Q,n):
    if n==0:return 0,1
    x,y=lucas(P,Q,n//2)
    u=x*(2*y-P*x)
    v=y*y-Q*x*x
    return (v,P*v-Q*u) if n%2 else (u,v)

def direct():
    total=0
    for p in (1021,12289):
        for Q in (2**24,-2**24):
            for P in (1,4095):
                vals=[1,p,2*p,4*p] if p==1021 else [1,p]
                for n in vals[1:]:
                    a=abs(lucas(P,Q,n)[0])
                    b=abs(P*P-4*Q)
                    for q in [2,p]:
                        if n%q==0:
                            b*=lucas(P,Q,n//q)[0]
                    while (g:=gcd(a,b))>1:
                        a//=g
                    assert a%2 and isqrt(a)**2!=a
                    total+=1
    return total

if __name__=='__main__':
    assert __debug__
    print("stride checks",radius_tests())
    print("cyclotomic scaling checks",box_tests())
    count=0
    for idx in [[1],[11,25,36],[63,65,128]]:
        for P,Q,s in product([1,31,4095],[2**24,-2**24,5*2**33],[-1,1]):
            scaled_branch(P,Q,idx,s)
            count+=1
    print("Laurent branch checks",count)
    print("direct Lucas witnesses",direct())
