"""One-orbit certificates for prime and 3q conductors. No external packages."""
from functools import cache
from itertools import combinations
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name("audit-many.py"))).items()
                  if not k.startswith("_")})


def check(p, composite):
    data = setup(p)
    if not data:
        return
    f,r,b,n,H,C,W,g,poly = data
    N = 3*p if composite else p
    m = 2*f if composite else f
    assert p%3==2 and p>13 and f%2==0
    assert pow(2,f,p)==p-1
    assert m*r == (p-1 if composite else (p-1)//2)
    assert poly.bit_length()==2*f+1
    # Circular digit and signature ranks.
    def s(i):
        return sum(1<<(i*j%p) for j in range(1,p,2))
    rk = rank([s(1)^s(i) for i in range(1,p//2+1)]+[(1<<p)-2])
    assert rk == p//2
    if composite:
        order3 = len({pow(3,k,p) for k in range(p-1)})
        assert order3 == p-1
        I = [i for i in range(1,N,3) if i%p]
        signs = [sum((a*i//N%2)<<j for j,i in enumerate(I))
                 for a in range(1,2*N,6) if a%p]
        assert rank(signs+[(1<<(p-1))-1]) == p-2
    # Arithmetic at a dyadic factor. The conjugates over places are
    # indexed by substituting zeta_q -> zeta_q^(g^j), fixing omega.
    def mul(x,y):
        return rem(add(x<<i for i in bits(y)),poly)
    def inv(x):
        u,v,a,b0=x,poly,1,0
        while u!=1:
            assert u
            if u.bit_length()<v.bit_length():
                u,v,a,b0=v,u,b0,a
            k = u.bit_length()-v.bit_length()
            u ^= v<<k
            a ^= b0<<k
        assert mul(x,a)==1
        return rem(a,poly)
    @cache
    def square(x):
        return mul(x,x)
    @cache
    def trace(x):
        y = 0
        for i in range(m):
            y = square(y)^x
        assert y in (0,1)
        return y
    omega = 1
    if composite:
        for j in range(1,p):
            y = 0
            for i in range(f):
                y = square(square(y)) ^ rem(1<<j,poly)
            if y>1:
                omega = y
                break
        assert square(omega)^omega == 1
    eta = []
    for j in range(r):
        k = pow(g,j,p)
        z = mul(omega,rem(1<<k,poly))
        t = z ^ inv(z)
        orbit = []
        for i in range(m):
            orbit.append(t)
            t = square(t)
        assert t==orbit[0] and len(set(orbit))==m
        eta.append(orbit)
    @cache
    def edge(l):
        return sum(trace(mul(o[0],inv(o[0]^o[l])))<<j for j,o in enumerate(eta))
    @cache
    def rows(z):
        hz = add(H[i] for i in bits(z))
        return [sum(((h>>j)&(z>>i)&1)<<i for i,h in enumerate(H)) ^ (hz & (1<<j))
                for j in range(r)]
    @cache
    def roots(c,j,i):
        a=eta[j][i]
        return a if c is None else inv(a^(c%2))
    @cache
    def gram(c,l):
        return sum(trace(mul(roots(c,j,0),roots(c,j,l)))<<j for j in range(r))

    def ok_real(c,L):
        if not composite:
            return True
        minima=set()
        for t in I:
            h = next(a for a in range(g,N,p) if a%3==1)
            e=[t*pow(2,i%m,N)*pow(h,i//m,N)%N for i in L]
            x=[min(i,N-i) for i in e]
            def neg(i,j):
                if c is None:
                    return x[i]>x[j]
                def below(u):
                    return {-2:False,2:True,1:6*u>N,-1:3*u>N}[c]
                return (x[i]<x[j]) ^ below(x[i]) ^ below(x[j])
            nr=neg(0,2)^neg(1,3)
            nt=neg(0,3)^neg(1,2)
            ns=neg(0,1)^neg(2,3)
            minima.add(0 if not nr and not nt else (1 if nr and ns else 2))
            if len(minima)>1:
                return True
        return False
    # Two roots from each orbit. j+r maps back via a Frobenius shift,
    # so use actual powers, without reducing the exponent j modulo r.
    @cache
    def mix(j,i):
        y = mul(omega,rem(1<<pow(g,j,p),poly))
        t = y ^ inv(y)
        for _ in range(i):
            t = square(t)
        return t
    @cache
    def mixed_pair(i,k):
        x = y = 0
        for v in range(r):
            a = mix(v+i//m,i%m)
            b0 = mix(v+k//m,k%m)
            x |= trace(mul(a,inv(a^b0)))<<v
            y |= trace(mul(a,b0))<<v
        return x,y
    def mixed():
        for j in range(1,r):
            for i in range(1,min(f,7)):
                for k,l in combinations(range(min(f,8)),2):
                    yield i,j*m+k,j*m+l
    def find(c,second=False):
        T = [trace(roots(c,j,0)) for j in range(r)]
        if c in (None,1,-1):
            assert sum(T)%2 == 1 and r%2==0
        for b0,d,e in (mixed() if second else combinations(range(1,min(m,18)),3)):
            if not second and composite and len({i%f for i in (0,b0,d,e)})<4:
                continue
            def match(a):
                return a(d)^a(e-b0),a(e)^a(d-b0),a(b0)^a(e-d)
            if second:
                assert c is None
                def mm(h):
                    def a(i,j):
                        return mixed_pair(i,j)[h]
                    return a(0,d)^a(b0,e),a(0,e)^a(b0,d),a(0,b0)^a(d,e)
                R,U,V=mm(0)
            else:
                R,U,V=match(edge)
            rr,tt,ss=rows(R),rows(U),rows(V)
            mat=[(x^y) | x<<r for x,y in zip(rr,tt)] + [x | (x^y)<<r for x,y in zip(rr,ss)]
            if rank(mat)!=2*r-2:
                continue
            x,y,z=mm(1) if second else match(lambda l: gram(c,l))
            rhs=(x^y) | (x^z)<<r
            if any(parity(w & rhs) for w in left(mat)) and ok_real(c,(0,b0,d,e)):
                return (0,b0,d,e)
        return None
    results = [find(c) for c in (None,1,-1,2,-2)]
    if composite and results[0] is None:
        results[0] = find(None,True)
    print(N,m,r,rank(W.values()),*results,flush=True)
    return results


if __name__=="__main__":
    assert __debug__
    print('N orbit places span infinity 1 -1 2 -2')
    for p in [257,353,401,449,641,929,977,4481]:
        check(p,False)
        if p<4000:
            check(p,True)
