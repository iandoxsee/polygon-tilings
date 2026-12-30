"""Check all nine binary obstructions at each of 45 and 75. No dependencies."""
from functools import cache
from math import gcd
from itertools import product


def space(rows):
    pivots={}
    def reduce(x):
        while x and x.bit_length() in pivots:x^=pivots[x.bit_length()]
        return x
    for row in rows:
        w=reduce(row)
        if w:pivots[w.bit_length()]=w
    return reduce,len(pivots)


def real_factor(n):
    # Polynomials in u=eta_1 over F_2, bit i for u^i.
    a,b,s=0,2,1
    for i in range(n//2):
        s^=b
        a,b=b,(b<<1)^a
    for k in range(3,n,2):
        if n%k:continue
        r=real_factor(k)
        q=0
        while s:
            j=s.bit_length()-r.bit_length()
            assert j>=0
            q^=1<<j
            s^=r<<j
        s=q
    return s


def check(n):
    ids=[i for i in range(1,n//2+1) if gcd(n,i)==1]
    d=len(ids)
    def ix(i):return min(i%n,-i%n)
    assert len({ix(2**i) for i in range(d)})==d
    poly=real_factor(n)
    assert poly.bit_length()==d+1
    E=[0,2]
    for i in range(2,n//2+1):
        t=(E[-1]<<1)^E[-2]
        E.append(t if t<1<<d else t^poly)
    def mul(a,b):
        v=0
        while b:
            if b&1:v^=a
            a<<=1
            if a>>d:a^=poly
            b>>=1
        return v
    def sq(x):return mul(x,x)
    @cache
    def inv(x):
        a=x
        for _ in range(d-2):a=mul(sq(a),x)
        assert mul(x,sq(a))==1
        return sq(a)

    # Precompute one Artin-Schreier solution for each soluble right side by elimination.
    rows={}
    for i in range(1,d):
        x,y=sq(1<<i)^(1<<i),1<<i
        while x and x.bit_length() in rows:
            a,b=rows[x.bit_length()]
            x^=a;y^=b
        assert x
        rows[x.bit_length()]=x,y
    def roots(x):
        y=0
        while x:
            if x.bit_length() not in rows:return []
            a,b=rows[x.bit_length()]
            x^=a;y^=b
        return [y,y^1]

    def signs(fn):return sum(int(fn(j))<<k for k,j in enumerate(ids))
    def diff(i,j):return mul(E[j],inv(E[i]^E[j])),signs(lambda h:ix(i*h)>ix(j*h))
    mask=(1<<d)-1
    units=[(1,mask),(1,0)] # -1 and 2-eta_1
    for f in range(3,n+1,2):
        if n%f:continue
        v=0
        for r in range(1,f,2):
            x=E[ix((n//f)*r*((n+1)//2))]
            if r>1 and gcd(r,f)==1:units.append((mul(v,inv(x)),signs(lambda j:(r*j//f-j//f)%2)))
            v^=x
    j=(n//15-1)//2
    units.append(diff(j+1,j))
    test,size=space(a|(b<<d) for a,b in units)
    assert size==d
    print(n,'unit rank',size,'digit rank',space(a for a,b in units)[1])

    # Prefix filter. Code 4 means twice-odd denominator. Codes 0 and 2 have twist 1.
    I=(1,2,4,7)
    def prefix(i,h):return signs(lambda j:ix(i*j) in ids[:h])
    def twist(i,c):
        x=E[i]
        if c==3:return sq(inv(x)),signs(lambda j:4*ix(j*i)>n)
        if abs(c)==1:
            return mul(1^x^(sq(x) if c<0 else 0),inv(1^sq(x))),signs(lambda j:3*ix(j*i)>n if c>0 else 6*ix(j*i)<n)
        return 0,0

    def candidates(c):
        def reduced(i,h):
            s=prefix(i,h)^twist(i,c)[1]
            return (s<<d)^(sq(E[i]) if c==4 else 0)
        return [h for h in range(d+1) if all(not test(reduced(i,h)^reduced(1,h)) for i in ids)]
    assert candidates(4)==[]
    print(n,'twice-odd denominator excluded')
    for c in (2,0,1,-1,3):
        cuts=candidates(c)
        du=su=0
        for i in I:
            x,y=twist(i,c)
            du^=x;su^=y
        for h in cuts:
            s=su
            for i in I:s^=prefix(i,h)
            assert s==0

        a,b,k,f=I
        def delta(i,j,l,m):
            x,y=diff(i,j);u,v=diff(l,m)
            return du^x^u,su^y^v
        dr,sr=delta(a,b,f,k)
        dt,st=delta(a,k,f,b)
        ds,ss=delta(k,b,f,a)
        def pair(x,y,v,w):
            bad=(v&~sr&~st)|(w&sr&ss)|((v^w)&st&~ss)
            return x|(y<<d)|(bad<<(2*d))
        cols=[pair(x,0,v,0) for x,v in units]+[pair(0,x,0,v) for x,v in units]
        if n==45:
            for i,j in [(2,3),(4,5)]:
                l,v=diff(i,j)
                cols.append(pair(l,0,v,0))
        red,size=space(cols)
        assert size==2*d+2*(n==45)

        def exclude(R,T):
            choices=list(product(roots(R),roots(T)))
            if not choices:return 'local'
            for i,j in choices:
                x=R^T^mul(sq(i),dr)^mul(sq(j),dt)
                y=T^mul(sq(i),1^dr)^mul(sq(i^j),1^ds)
                assert red(pair(x,y,0,0))
            return 'signs'

        A,B,C,H=(E[i] if c==2 else inv(E[i]^(abs(c)==1)) for i in I)
        S=A^B^C^H
        R,T=mul(A^B,H^C),mul(A^C,H^B)
        deep=exclude(R,T)
        shallow='skip'
        if c!=0:
            assert S
            labels=[]
            for j in roots(S):
                m=sq(inv(1^j))
                labels.append(exclude(mul(R,m),mul(T,m)))
            shallow='/'.join(labels) if labels else 'no root'
        print(n,'code',c,'cuts',cuts,'Kummer rank',size,'deep',deep,'shallow',shallow)


if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    for n in (45,75):check(n)
