"""Second implementation of the all-depth rank test.
Use the cyclotomic polynomial, direct squaring and conjugates of a single unit.
Ian Doxsee used Astra 6.3 extensively. Requires SymPy."""
from sympy import primitive_root,primerange
from audit_torsion_signs import rows

def verify(p,j):
    d=p//2
    mod=(1<<p)-1
    def norm(z):
        while z.bit_length()>=p:z ^= mod<<(z.bit_length()-p)
        return z
    def inv(x):
        a,b,c,e=x,mod,1,0
        while b:
            z=a.bit_length()-b.bit_length()
            if z<0:
                a,b,c,e=b,a,e,c
                z=-z
            a^=b<<z
            c^=e<<z
        assert a==1
        return norm(c)
    def bits(t):
        while t:
            s=(t&-t)
            yield s.bit_length()-1
            t-=s
    def mul(x,y):
        z=0
        for a in bits(x):z^=y<<a
        return norm(z)
    def digit(terms):
        # terms are pairs (signed coefficient, exponent) prior to reduction
        z=0
        den=0
        for k,(c,i) in enumerate(terms):
            den^=(c%2)<<((2*i)%p)
            z^=((c*(1-c)//2)%2)<<((2*i)%p)
            for a,l in terms[:k]:z^=((a*c)%2)<<((i+l)%p)
        return mul(norm(z),inv(norm(den)))
    def fold(i):return min(i%p,-i%p)
    def conjugate(x,h):
        z=0
        for i in bits(x):z^=1<<(i*h%p)
        return norm(z)
    a=int(primitive_root(p))
    if not a%2:a+=p
    u=digit([(1,k) for k in range(-(a//2),a//2+1)])
    M={}
    def reduce(x,y):
        while x and (l:=(x&-x)) in M:
            v,w=M[l]
            x^=v
            y^=w
        return x,y
    J=range(1,d+1)
    for h in J:
        x,y=reduce(conjugate(u,h),sum(1<<i for i in J if (a*fold(i*h)//p)%2))
        if x:M[x&-x]=x,y
    if j is None:
        assert len(M)<d
        return
    assert len(M)==d
    def sign(x):
        z,y=reduce(x,0)
        assert z==0
        return y
    def diff(a,b):return digit([(1,a),(1,-a),(-1,b),(-1,-b)])
    a,b,k,f=1,2,pow(2,j-1,p),pow(2,j,p)
    R=diff(a,b)^diff(f,k)
    T=diff(a,k)^diff(f,b)
    S=diff(a,f)^diff(b,k)
    # Check root ordering by the signs of the three differences.
    def neg(i,j):return sum(1<<l for l in J if fold(l*i)>fold(l*j))
    nr=neg(a,b)^neg(f,k)
    nt=neg(a,k)^neg(f,b)
    ns=neg(a,f)^neg(b,k)
    assert (nr,nt,ns)==(sign(R),sign(T),sign(S))
    # Use a basis of fixed sums under Frobenius. Remove one common bit per row.
    periods=[]
    seen=set()
    for i in J:
        if i in seen:continue
        x=0
        while i not in seen:
            seen.add(i)
            x^=(1<<i)^(1<<(p-i))
            i=fold(i*2)
        periods.append(norm(x))
    cols=[]
    for e in periods[1:]:
        for A,B in [(R^T,R^1),(R,R^S)]:
            x,y=sign(mul(e,A)),sign(mul(e,B))
            cols.append((x&~(nr|nt)) | (y&nr&ns) | ((x^y)&nt&~ns))
    # Full column rank by elimination along real embeddings.
    for i in J:
        if any(c>>i&1 for c in cols):
            t=next(c for c in cols if c>>i&1)
            cols.remove(t)
            cols=[(c^t if c>>i&1 else c) for c in cols]
    assert not cols
    assert sum(fold(a*f)%2+fold(a*k*pow(b,-1,p))%2 for a in J if a%2)%2
    return len(periods)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    ok=0
    for p in [p for p in primerange(17,500) if p%8 in (3,5)]+[643,691,1579]:
        result=rows(p)
        if result is None:verify(p,None)
        else:
            h,j,rank=result
            assert verify(p,j)==h
            assert rank==2*h-2
            ok+=1
            if h>1:print(p,h,j,rank)
    print("Verified",ok,"positive rank certificates")
