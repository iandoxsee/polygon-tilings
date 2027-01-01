"""Independent algebra checks using a mod-4 ring and the original quarter floors."""
from math import gcd
from check_arbitrary import primes,kernel,data,cert

def mod4(m):
    # Modulo 4, theta^4=-1 and 1+w+...+w^(m-1)=0. No field assumptions.
    def normalize(raw):
        v={}
        for (i,j),a in raw.items():
            k=(i%4,j%m)
            v[k]=(v.get(k,0)+(-1)**((i//4)%2)*a)%4
        return {(i,j):t for i in range(4) for j in range(m-1)
                if (t:=(v.get((i,j),0)-v.get((i,m-1),0))%4)}
    class R:
        def __init__(self,v):self.v=normalize(v)
        def __add__(self,x):
            w=dict(self.v)
            for a,b in x.v.items():w[a]=w.get(a,0)+b
            return R(w)
        def __neg__(self):return R({k:-v for k,v in self.v.items()})
        def __mul__(self,x):
            w={}
            for (i,j),a in self.v.items():
                for (k,l),b in x.v.items():
                    u=i+k,j+l
                    w[u]=w.get(u,0)+a*b
            return R(w)
        def __pow__(self,n):
            y=one
            for _ in range(n):y=y*self
            return y
        def __eq__(self,x):return self.v==x.v
    def mon(i,j):return R({(i,j):1})
    one=mon(0,0);two=one+one;rt=mon(1,0)+mon(-1,0)
    def b(t):return R({(0,t*(2*i+1)):-1 for i in range(1,m,2)})
    def trace(a):return mon(a,1)+mon(-a,-1)
    assert rt*rt==two and trace(0)*b(1)==one
    lam=trace(1)*b(1)+(-one)
    r=b(1);s=b(pow(2,-1,m));t=b(pow(4,-1,m))
    for j in [0,1]:
        xi=trace(2*j)
        root=t if j else s+t
        digit=r+s+root
        square=((one+rt*s)*(one+lam**3*root))**2
        assert xi+two*rt==(xi+two)*square*(one+lam**7*digit)
def ranks():
    # Calculate the actual quarter autocorrelation without any centered identities.
    count=0
    for p in primes(300):
        log,rows=data(p)
        n=(p-1)//2
        v=[0]*n
        for x in range(1,n+1):
            v[log[x]]=sum(p<4*(x*j%p)<3*p for j in range(p//4+1,n+1))%2
        assert len(set(v))==2
        assert all(sum(v[k] for k in row)%2==0 for row in rows)
        for t in (2,4,8):
            for S in ((),(2,),(3,5),(7,11),(3,3,5),(5,7,11,13)):
                if p in S:continue
                shifts=[1,t]
                for s in S:shifts += [s*i for i in shifts]
                def w(x):return sum(2*x*k*j//p for k in shifts for j in range(p//4+1,n+1))%2
                miss=all(w(x)==w(1) for x in range(2,n+1))
                H=kernel(p,S,t)
                rec=all(sum(v[(i+j)%n] for j in range(H.bit_length()) if H>>j&1)%2==0 for i in range(n))
                assert rec==miss and not (cert(p,S,t) and miss)
                count+=1
    return count
if __name__=='__main__':
    assert __debug__
    for m in range(5,80,2):mod4(m)
    print('Unexpanded mod-4 identities passed at 38 odd orders, both parities')
    print('Recurrence equivalences from direct floors',ranks())
