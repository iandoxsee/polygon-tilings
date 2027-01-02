"""One pair per batch, with many tests on the same inputs. No floating point."""
from math import gcd, lcm, prod, isqrt
from itertools import count, combinations
from sympy import factorint, isprime, sqrt_mod, totient
from sympy.ntheory.modular import crt

def data(x,y):
    P=x*x-16*y*y
    b=y*(29*x+270*y)
    return P,b,[(y*y,(29*x+270*y)**2),((x-4*y)**2,(x+4*y)**2),
        (P-b,P+b),((x-18*y)**2-968*y*y,(x+18*y)**2-98*y*y),
        ((x-10*y)**2-2352*y*y,(x+10*y)**2-3*y*y),(P-2*b,P+2*b)]

def value(P,b,n):
    u,v=0,1
    for _ in range(n):u,v=v,P*v-b*b*u
    return u

def valuation_one(n,bad):
    # Direct search for a simple primitive zero of the original U_n
    # modulo a split prime, then choose the nonvanishing second digit.
    for k in count(1):
        ell=2*n*k+1
        if bad%ell==0 or not isprime(ell):continue
        for t in range(ell):
            P,b,rows=data(t,1)
            if any(a*c%ell==0 for a,c in rows):continue
            u,v=0,1
            for j in range(1,n+1):
                u,v=v,(P*v-b*b*u)%ell
                if u==0:break
            if j!=n or u:continue
            a=value(P,b,n)%(ell*ell)
            P1,b1,_=data(t+ell,1)
            c=value(P1,b1,n)%(ell*ell)
            if a!=c:return ell,t if a else t+ell

def choose_pair(ns):
    # Work with bad primes for this certificate by direct verification.
    S=8*prod(p for p in range(2,101) if isprime(p))*prod(ns)
    u0=S
    cond=[]
    for n in ns:
        p,t=valuation_one(n,S*prod(e for e,_ in cond))
        cond.append((p,t))
    # At least three prescribed distinct divisors in every displacement.
    extra=[]
    for i in range(1,6):
        chosen=set()
        for t in count(11):
            P,b,rows=data(t,1)
            if not prod(rows[i]):continue
            for p in factorint(abs(prod(rows[i]))):
                if gcd(p,S*prod(e for e,_ in cond+extra)*b)>1:continue
                if i>1 and P%p==0:continue
                chosen.add(p)
                extra.append((p,t))
                break
            if len(chosen)>=3:break
    mods=[S]+[p*p for p,_ in cond]+[p for p,_ in extra]
    residues=[1]+[(29*t+270)*u0 for p,t in cond+extra]
    v0,step=map(int,crt(mods,residues))
    v0+=100*step
    assert gcd(u0,v0)==1
    forms=[(1,u0),(2,1),(80,v0),(76,1)]
    # For q the four integer blocks are pairwise coprime along this path.
    T=step*prod(abs(a*d-b*c) for (a,b),(c,d) in combinations(forms,2))
    assert T>0
    for scale in range(1,21):
        a,b,c,d=[m*scale*T+j for m,j in forms]
        y=29*a*b
        x=c*d-270*a*b
        P,q,rows=data(x,y)
        rows[0]=((29**2*a*b)**2,(c*d)**2)
        if 90*y<x<100*y and gcd(P,q)==1 and all(gcd(l,r)==1 for l,r in rows):break
    else:raise AssertionError("progression")
    blocks=[29**2*a,b,c,d]
    assert prod(blocks)==q and all(gcd(l,r)==1 for l,r in combinations(blocks,2))
    assert P>2*q>0 and (P-1)%S==q%S==0
    assert all(P<100000*x and x<100000*P for pair in rows for x in pair)
    assert all(P<10**10*x**4 and x**4<10**10*P for x in blocks)
    assert all(l*r==z for (l,r),z in zip(rows,[q*q]+[P*P-i*q*q for i in range(5)]))
    for i in range(1,6):
        assert all(prod(rows[i])%p==0 for p,_ in extra[3*(i-1):3*i])
    return P,q,rows,S,cond,blocks

def layer(P,Q,n):
    u=[0,1]
    for j in range(2,n+1):u.append(P*u[-1]-Q*u[-2])
    v,t=divmod(u[n],lcm(*(abs(u[n//p]) for p in factorint(n))))
    assert t==0
    return abs(v)

def hensel(F,a,z,k):
    r=a%z
    assert (r*r-F)%z==0 and gcd(z,2*r)==1
    inv=pow(2*r,-1,z)
    m=z
    for i in range(1,k):
        r+=m*((F-r*r)//m*inv%z)
        m*=z
    return r,m

def short_root(F,P,q,rows,k,S):
    mods=[]
    values=[]
    d=k[0]
    for i,exp in enumerate(k[1:]):
        if not exp:continue
        for j,z in enumerate(rows[i]):
            w=z&-z
            if w>1:
                assert i==j==0
                a=next(int(v) for v in sqrt_mod(F,w**exp,all_roots=True) if v%4==1)
                mods.append(w**exp)
                values.append(a)
            r,m=hensel(F,(-1)**j*(P if i==0 else q)**d,z//w,exp)
            mods.append(m)
            values.append(r)
    assert all(gcd(m,l)==1 for m,l in combinations(mods,2))
    a,M=map(int,crt(mods,values))
    s=isqrt(F)
    h=s-(s-a)%M
    assert (h*h-F)%M==0 and 0<h<s+1 and h%S==1
    assert h*h<F and s-h<M and M*M<F
    return F.bit_length(),M.bit_length(),(s//M).bit_length()

def split_check(n,d,P,q,blocks,F):
    # For odd n, the two signed trace polynomials are obtained by
    # removing all smaller odd divisors from the central Lucas sums.
    from sympy import divisors,mobius
    U=[0,1]
    for i in range(2,n//2+2):U.append(P*U[-1]-q*q*U[-2])
    answer=[]
    roots=[]
    for sg,pattern in [(1,(1,-1,1,-1)),(-1,(1,-1,-1,1))]:
        top=bot=1
        for m in divisors(n):
            z=U[(m+1)//2]+sg*q*U[(m-1)//2]
            mu=mobius(n//m)
            if mu==1:top*=z
            if mu==-1:bot*=z
        f,r=divmod(top,bot)
        assert not r and f>0 and (f-P**d)%q==0
        answer.append(f)
        mods=[]
        values=[]
        h=d//2-1
        for a,s in zip(blocks,pattern):
            w=a&-a
            if w>1:
                assert s==1
                values.append(next(int(t) for t in sqrt_mod(f,w**h,all_roots=True) if t%4==1))
                mods.append(w**h)
            x,m=hensel(f,s*P**(d//2),a//w,h)
            mods.append(m)
            values.append(x)
        z,M=map(int,crt(mods,values))
        b=isqrt(f)
        root=b-(b-z)%M
        assert 0<root<=b and (root**2-f)%M==0 and M==q**h
        roots.append(root)
    assert prod(answer)==F and gcd(*answer)==1
    assert (prod(roots)**2-F)%M==0 and prod(roots)**2<F
    print(n,'both blocks pass with all four signs at order',h)

def test(ns,all_centers):
    P,q,rows,S,cond,blocks=choose_pair(ns)
    print('One common input for',ns,'with P bit length',P.bit_length())
    for n,(ell,_) in zip(ns,cond):
        F=layer(P,q*q,n)
        assert (F-1)%S==0 and gcd(n,F)==1 and F%ell==0 and F%(ell*ell)
        assert (P*P-4*q*q)%ell
        u,v=0,1
        for i in range(1,n+1):
            u,v=v,(P*v-q*q*u)%ell
            assert (u==0)==(i==n)
        d=int(totient(n))//2
        if all_centers:
            assert len([p for p in factorint(n) if p%2])>=3
            k=[(d-1)//12]*6
        else:k=[(d-1)//2]+[0]*5
        if n%2 and d%2==0:split_check(n,d,P,q,blocks,F)
        f,m,e=short_root(F,P,q,rows,[d]+k,S)
        print(n,'outside prime',ell,'orders',k,'bits of layer/modulus/error saving',f,m,e)

if __name__=='__main__':
    test(list(range(31,39)),False)
    test([105,165,210],True)
