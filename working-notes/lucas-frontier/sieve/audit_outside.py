"""Integer certificates for outside-pair.md. Python 3.9+, no packages."""
from math import gcd, isqrt

def factors(n):
    for j in range(2,isqrt(n)+1):
        if n%j==0:
            yield j
            while n%j==0:
                n//=j
    if n>1:
        yield n

def certificate(kind,d,base,r,sgn):
    assert list(factors(d))==[d] and d%7==1
    assert r==1 or (list(factors(r))==[r] and r!=d)
    odd=kind=='A'
    D=d*r
    logs={pow(base,j,d):j for j in range(d-1)}
    assert len(logs)==d-1
    Z=[1]
    for _ in range(6):
        x=Z[-1]<<1
        Z.append(x^11 if x&8 else x)
    def weight(x):
        return Z[sgn*logs[x%d]%7]
    def bit(x):
        e=int(r>1 and pow(x,(r-1)//2,r)!=1)
        if (r%4==3)==odd:
            assert d%4==3
            e^=logs[x%d]%2
        return e
    cols=[0,0]
    counts=[[0]*7 for _ in cols]
    for x in range(1,D//2+1 if odd else D):
        if gcd(x,D)>1:continue
        assert bit(D-x)^bit(x)==int(not odd)
        neg=3*x>D if odd else (x+(D+8*x)//(4*D)+(D+4*x)//(4*D))%2
        if neg:
            cols[bit(x)]^=weight(x)
            counts[bit(x)][sgn*logs[x%d]%7]+=1
    # For odd squarefree D, the Ramanujan sum is odd iff its argument is a unit.
    # Count indices in an arithmetic progression coprime to D by inclusion-exclusion.
    def C(a,b,length):
        def mult(f):
            return (length+f-1-(-a*pow(b,-1,f))%f)//f
        return length-mult(d)-(mult(r)-mult(D) if r>1 else 0)
    out=0
    for g in range(1,(d+1)//2):
        x=g if r==1 else g+d*((1-g)*pow(d,-1,r)%r)
        if odd:
            k=D//3+1
            v=sum(C(2*r+b*k,b,D//2-k+1) for b in (3*x,-3*x))
        else:
            v=C(r+6*x,8*x,(D-1)//2)
        if D<2100:
            if odd:
                w=sum(gcd(2*r+eps*3*x*j,D)==1 for j in range(D//3+1,D//2+1) for eps in [-1,1])
            else:
                w=sum(gcd(r+x*(8*j+6),D)==1 for j in range((D-1)//2))
            assert v==w
        if v%2:out^=weight(g)
    print(kind,d,base,r,sgn,cols,out,counts if d==29 else '')
    assert cols==[0,0] and out

def term(P,Q,n):
    a,b=0,1
    for x in bin(n)[2:]:
        a,b=a*(2*b-P*a),b*b-Q*a*a
        if x=='1':a,b=b,P*b-Q*a
    return a

def check(P,Q,n):
    assert gcd(P,Q)==1
    w=abs(term(P,Q,n))
    assert w
    for v in [abs(P*P-4*Q)]+[abs(term(P,Q,n//p)) for p in factors(n)]:
        while (g:=gcd(v,w))>1:
            w//=g
    assert isqrt(w)**2!=w,(P,Q,n)

if __name__=='__main__':
    for row in [('A',113,3,17,1),('A',659,2,13,-1),('A',1429,6,5,-1),
                ('B',29,2,23,1),('B',113,3,23,1),('B',113,3,31,1),
                ('B',7211,2,1,1)]:
        certificate(*row)
    count=0
    for d,c,s in [(113,17,1),(659,13,1),(1429,5,1),(29,23,1),
                  (113,23,1),(113,31,1),(7211,1,-1)]:
        for m in [1,3,5,7,15]:
            for P in [1,3,5,7,9,11,21,33]:
                if gcd(P,c)>1:continue
                check(P,4*c,d*m*(1 if s==1 else 2))
                count+=1
    # W=17 gives the external radical 17 even though |c|=1.
    for m in [1,3,5,7,15]:
        check(1,-4,226*m)
        count+=1
    print(count,'recurrence checks')
