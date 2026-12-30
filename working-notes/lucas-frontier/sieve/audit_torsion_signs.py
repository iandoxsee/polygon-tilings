"""Linear test at all depths for even centers. Requires SymPy.
Ian Doxsee used Astra 6.3 extensively."""
from sympy import primerange

def rows(p):
    d = p//2
    J = range(1,d+1)
    one = (1<<d)-1
    def fold(x):return min(x%p,(-x)%p)
    def eta(a):return (1<<(fold(a)-1)) if a%p else 0
    def mul(x,y):
        z=0
        for a in J:
            if x>>(a-1)&1:
                for b in J:
                    if y>>(b-1)&1:z ^= eta(a+b)^eta(a-b)
        return z
    def E(t):
        t=t%p
        if t%2==0:t+=p
        return sum(eta(t*j) for j in J if t*j//p%2)
    def reduce(x,v):
        while x and (k:=x.bit_length()) in table:
            a,b=table[k]
            x^=a
            v^=b
        return x,v
    table={d:(one,one)}
    for t in range(3,p,2):
        x,v=reduce(E(t),sum(eta(j) for j in J if t*j//p%2))
        if x:table[x.bit_length()]=(x,v)
    if len(table)<d:return None
    def signs(x):
        a,v=reduce(x,0)
        assert a==0
        return v
    def diff(a,b):return one^E(a+b)^E(a-b)
    H=[1]
    while (i:=fold(2*H[-1]))!=1:H.append(i)
    orbits={sum(eta(a*i) for i in H) for a in J}
    h=len(orbits)
    assert h*len(H)==d
    def g(i):return sum(fold(j*H[i])%2 for j in J if j%2)%2
    def rank(cols):
        M={}
        for x in cols:
            while x and x.bit_length() in M:x^=M[x.bit_length()]
            if x:M[x.bit_length()]=x
        return len(M)
    for j in range(3,len(H)):
        if g(j)==g(j-2):continue
        a,b,k,f=1,2,H[j-1],H[j]
        R=diff(a,b)^diff(f,k)
        T=diff(a,k)^diff(f,b)
        S=diff(a,f)^diff(b,k)
        zero=left=right=0
        for l in J:
            A,B,K,F=[fold(z*l) for z in (a,b,k,f)]
            r,t,s=(B-A)*(K-F),(K-A)*(B-F),(F-A)*(K-B)
            assert s==r-t
            if r>0 and t>0:zero|=eta(l)
            elif r<0 and s<0:left|=eta(l)
            else:right|=eta(l)
        def column(x,y):
            u,v=signs(x),signs(y)
            return (zero&u)^(left&v)^(right&(u^v))
        cols=[column(mul(c,R^T),mul(c,R^one)) for c in orbits]
        cols+=[column(mul(c,R),mul(c,R^S)) for c in orbits]
        a0=rank(cols)
        assert a0<=2*h-2
        if a0==2*h-2:return h,j,a0
    return h,None,None

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    for p in primerange(17,500):
        if p%8 in (3,5):print(p,rows(p))
