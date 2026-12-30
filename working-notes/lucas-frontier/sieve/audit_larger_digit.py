"""Direct checks of the larger-prime digit proof. Python 3 + SymPy."""
from math import gcd
from sympy import primerange, n_order
assert n_order(149,163)==162 and pow(2,27,81)==80


def check_crossings(p,q,d,K):
    W=p*q
    m=q*W
    R=m//d
    X=[j for j in range(min(K,R)+1,max(K,R)+1) if gcd(j,m)==1]
    def G(a):
        return sum(a*j//m for j in X)%2
    h=q//2
    s,t=q//d,q//(9-d)
    D=K//W
    B=h-(2*K+W)//(2*W)
    def A(L,y):
        return int(y%q<=L%q)+int(y*pow(p,-1,q)%q<=L//p%q)
    def C(y):
        return int(y%q<=h)+int(y*pow(p,-1,q)%q<=h)
    pairs=set()
    for a in range(2,2*q,2):
        slope=1+a*W
        x=-pow(a,-1,q)
        y=-x
        f=sum(A(K,i*x) for i in range(1,D+1))+sum(A(R,i*x) for i in range(1,s+1))
        g=sum(A(K,i*y)+C(i*y) for i in range(B+1,h+1))
        g+=sum(A(R,i*y)+C(i*y) for i in range(t+1,h+1))
        pairs.add(((G(slope)+f)%2,(G(slope)+G(2*slope+m)+g)%2))
    assert len(pairs)==1,(p,q,d,K,R,D,B,pairs)
    if K!=R:
        assert any(G(a*W+1) or G(2*(a*W+1)+m) for a in range(2,2*q,2))


def small_checks():
    count=0
    for p,q in [(7,11),(11,19),(13,19),(19,23),(23,31),(29,31)]:
        assert q%4==3
        if (q%p in (1,p-1) or
                2 not in {pow(p,i,q)*e%q for i in range(q) for e in (1,-1)}):
            continue
        m=p*q*q
        h=q//2
        for d in (3,6):
            s=q//d
            X=set(range(1,s+1))
            def fold(k):
                return min(k%q,q-1-k%q)
            allowed=set()
            for K in range(p*q):
                Y=X^set(range(1,fold(K)+1))
                Z=X^set(range(1,fold(K//p)+1))
                if Y=={min(p*z%q,-p*z%q) for z in Z}:
                    allowed.add(K)
            for K in range(m//2+1):
                if K%(p*q) in allowed:
                    check_crossings(p,q,d,K)
                    count+=q-1
    return count


print("crossing comparisons",small_checks())
count=0
for q in primerange(79,600):
    if q%4!=3:
        continue
    h=q//2
    for d in (3,6):
        s,t=q//d,q//(9-d)
        F=[0]*(h+1)
        for i in range(1,h+1):
            F[i]=F[i-1]^sum(1<<j for j in range(1,h+1)
                             if min(i*j%q,-i*j%q)<=s)
        def invariant(X):
            return all(((X>>i)^(X>>min(2*i%q,-2*i%q)))%2==0
                       for i in range(1,h+1))
        for D in range(h+1):
            for B in (h-D-1,h-D):
                if B<0:
                    continue
                assert (invariant(F[D]^F[s]) and invariant(F[B]^F[t]))==((D,B)==(s,t))
                count+=1
        if d==6:
            for z in range(1,s+1):
                assert any(min(z*pow(i,-1,q)%q,-z*pow(i,-1,q)%q)>s
                           for i in range(1,s+1))
print("digit pairs",count)
