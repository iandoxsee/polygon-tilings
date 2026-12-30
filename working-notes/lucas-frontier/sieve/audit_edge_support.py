"""Frobenius edge equations for odd composite squarefree supports coprime to six.
Python 3.10+, SymPy. Ian Doxsee used Astra 6.3 extensively.
A return of j>0 means inconsistency at step j. Zero means inconclusive.
"""
from sympy import factorint,n_order,divisors
from math import gcd,lcm

def order(a,n):
    r=int(n_order(a,n))
    return r//2 if r%2==0 and pow(a,r//2,n)==n-1 else r

def test(n,ps,odd,b=1):
    # Center codes are 0 for ±2, 1 for ±1 and 2 for infinity.
    r=order(pow(4,b,n),n)
    S=[i for i in range(1,n//2+1) if gcd(i,n)==1 and ((3*i>n) if odd else (i%2))]
    def g(j):
        a=pow(4,b*j,n)
        if odd==2:return (gcd(a-1,n)==1)^(gcd(a+1,n)==1)
        return sum((3*min((i*a)%n,(-i*a)%n)>n if odd else min((i*a)%n,(-i*a)%n)%2) for i in S)%2
    # Unknown columns from inertia, keeping duplicates harmlessly.
    H=[]
    for p in ps:
        if p%8 not in (3,5):continue
        t=order(pow(2,b,n//p),n//p)
        if t%2==1 or (r//(t//2))%2 or order(p,n//p)%2==0:continue
        H.append(t//2)
    # Lowest bit is the measured trace, others are the permitted columns.
    rows={}
    for j in range(1,r//2+1):
        E=1 + 2*(j%2)*(r%2==0)+sum((4<<i) for i,t in enumerate(H) if j%t==0 and (j//t)%2)
        x=E*2+g(j)
        while x>1:
            t=x.bit_length()
            if t not in rows:rows[t]=x;break
            x^=rows[t]
        if x==1:return j
    return 0

def sign(n,r):
    xs=[i for i in range(1,n//2+1) if gcd(i,n)==1]
    d=len(xs)
    piv={d:(1<<d)-1}
    def red(v):
        while v and v.bit_length() in piv:v^=piv[v.bit_length()]
        return v
    for f in reversed(divisors(n)[1:]):
        l=[min(i%f,-i%f) for i in xs]
        for j in range(3,f,2):
            if gcd(j,f)>1:continue
            v=red(sum((j*i//f%2)<<k for k,i in enumerate(l)))
            if v:piv[v.bit_length()]=v
            if not red(3):return 1
    return next(a for a in divisors(r) if not red(1^(1<<xs.index(min(pow(2,a,n),-pow(2,a,n)%n)))))

def prefixes(n,M):
    xs=[i for i in range(1,n//2+1) if gcd(i,n)==1]
    seen=set();v=0
    mask=(1<<(n-M-1))-1
    for i in xs:
        if v in seen:return False
        seen.add(v)
        col=sum((min(j*i%n,-j*i%n)%2)<<(j-1) for j in range(1,n))
        v^=(col^(col>>M))&mask
    return v==0

def wedge(n,ps):
    # Test alternating forms on the unreduced group of quadratic bits:
    # impose vanishing on -1 and each inertia/Frobenius pair.
    from itertools import combinations
    L=len(ps);bits=[(1<<i) for i in range(L)]
    rel=sum(a for a,p in zip(bits,ps) if p%4==3)
    def outer(x,y):
        return sum((1<<k) for k,(a,b) in enumerate(combinations(bits,2))
               if (bool(x&a) and bool(y&b))^(bool(x&b) and bool(y&a)))
    rows={}
    for p,a in zip(ps,bits):
        frob=sum(b for b,q in zip(bits,ps) if pow(p,q//2,q)==q-1)
        for x in [outer(a,frob),outer(a,rel)]:
            while x and x.bit_length() in rows:x^=rows[x.bit_length()]
            if x:rows[x.bit_length()]=x
    return len(rows)==L*(L-1)//2

def overlap(d,k,odd):
    m=1<<k
    if odd:
        a=(m-(-1)**k)//3
        return sum((3*i+2)*d//(3*m)-(3*i+1)*d//(3*m)
                   for i in range(a,m//2))%2
    return sum((i*d+2*m)//(4*m) for i in range(1,m,2))%2

def scan():
    total=0
    ratio=[0]*3
    small=[0]*3
    old=[0]*3
    matched=[0]*3
    for n in range(35,5001,2):
        ps=factorint(n)
        if 3 in ps or len(ps)<2 or max(ps.values())>1:continue
        total+=1
        for t in range(3):
            ratio[t]+=bool(test(n,ps,t))
        if n>1200:continue
        r=order(2,n);a=sign(n,r);q=max(ps);M=n//q
        L=order(2,M) if q%M in (1,M-1) else 1
        fix=wedge(n,ps)
        assert prefixes(n,M)
        b=a if fix else gcd(8*a,r)
        j0=gcd(8*lcm(a,L),r)
        for t in range(3):
            small[t]+=bool(test(n,ps,t,j0))
            used=bool(test(n,ps,t,b))
            matched[t]+=used
            old[t]+=used and b==1
        for k in range(2,9):
            x=1<<k
            for t in (0,1):
                U={i for i in range(1,n//2+1) if gcd(i,n)==1 and (3*i>n if t else i%2)}
                direct=sum(min(x*i%n,-x*i%n) in U for i in U)%2
                assert direct==sum(overlap(d,k,t) for d in divisors(n))%2
        if n in (655,715,1199):print(n,r,a,L,b,[test(n,ps,t,b) for t in range(3)])
    print('Ratio test b=1 through 5000', total,ratio)
    print('No prefix test through 1200',small)
    print('Matched, b=1 only',old,'all b',matched)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    scan()
