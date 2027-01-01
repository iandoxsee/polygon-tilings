"""Exact examples and finite polynomial checks for deterministic-next.md."""
from math import gcd,prod


def primes(n):
    ans=[]
    d=2
    while d*d<=n:
        if n%d==0:
            ans.append(d)
            while n%d==0:
                n//=d
        d+=1
    if n>1:
        ans.append(n)
    return ans


def U(P,Q,n):
    a,b=0,1
    for _ in range(n):
        a,b=b,P*b-Q*a
    return a


def example(P,Q,q,H,l):
    assert primes(q)==[q] and q%24==1 and (q-1)%H==0
    assert pow(P*P-4*Q,(q-1)//2,q)==1
    k=prod(primes(H))
    s=H//k
    assert max(primes(k))>3 and (Q%2 or pow(Q,s,8)==0)
    assert U(P,Q,H)%q==0 and all(U(P,Q,H//r)%q for r in primes(H))
    c=abs(Q*U(P,Q,6*s))
    assert c%l==0 and primes(l)==[l]
    assert all(pow(r,(q-1)//2,q)==1 for r in primes(2*c))
    assert pow(l,(q-1)//4,q)==q-1
    if l==2:
        assert all(pow(r,(q-1)//4,q)==1 for r in primes(c) if r!=2)
    else:
        assert pow(2,(q-1)//4,q)==1
    print((P,Q),'q',q,'H',H,'s',s,'coefficient and term primes',primes(c),
          'obstruction',l,'fourth-power test',pow(l,(q-1)//4,q))


def mul(a,b):
    q=len(a)
    z=[0]*q
    items=[(j,u) for j,u in enumerate(b) if u]
    for i,t in enumerate(a):
        if not t:continue
        for j,u in items:
            z[(i+j)%q]+=t*u
    return [t%8 for t in z]


def test(q,g,r):
    # At k=r prime, F_I(X)=prod_{h in I} sum_{j<r} zeta^{hj} X^j.
    # Evaluate at X+1/X=b in (Z/8)[zeta, X], X^2=bX-1.
    # For the ratio the common normalization X^{-D/2} cancels.
    u=next(a for a in range(2,q) if all(pow(a,(q-1)//p,q)!=1 for p in primes(q-1)))
    j=next(i for i in range(q-1) if pow(u,i,q)==r)
    if 1+gcd(j,g)<g-1:return 0
    def F(i,b):
        z=[1]+[0]*(q-1)
        w=[0]*q
        for e in range(i,q-1,g):
            h=pow(u,e,q)
            a,c=[0]*q,[0]*q
            x,y=1,0
            for j in range(r):
                a[h*j%q]+=x
                c[h*j%q]+=y
                x,y=-y%8,(x+b*y)%8
            za,zc,wa,wc=mul(z,a),mul(z,c),mul(w,a),mul(w,c)
            z=[(x-y)%8 for x,y in zip(za,wc)]
            w=[(x+y+b*t)%8 for x,y,t in zip(zc,wa,wc)]
        return z,w
    def normalized(i,b):
        a,c=F(i,b)
        for _ in range((q-1)//g*(r-1)//2):
            a,c=[(b*x+y)%8 for x,y in zip(a,c)],[-x%8 for x in a]
        assert len(set(c))==1
        return a
    for b in (-1,1):
        x=mul(normalized(0,b),normalized(1,b+4))
        y=mul(normalized(1,b),normalized(0,b+4))
        # A multiple of Phi_q has all q coordinates equal.
        assert len({(a-b)%8 for a,b in zip(x,y)})==1
    return 2


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    example(3,5,8089,1011,2)
    example(1,2,12049,6024,47)
    count=0
    for q in (73,97,193,241,337):
        for r in primes(q-1):
            if r>3:
                for g in (4,8,16):
                    if (q-1)%(2*g)==0:
                        count+=test(q,g,r)
    print('Dyadic cross-products modulo 8 verified',count)
