from sympy import primerange, primitive_root, divisors, n_order
from math import lcm
def test(p):
    d=(p-1)//2; m=d
    while m%2==0:m//=2
    B=d//m//2
    g=int(primitive_root(p))
    if g%2==0:g+=p
    # Real embeddings ordered by powers of the multiplier.
    a=1;w=0
    for j in range(d):
        r=min(a,p-a)
        if (g*r//p)%2:w|=1<<j
        a=a*g%p
    assert w.bit_count()%2==1
    v=(1<<d)|1
    while w:
        while v.bit_length()>=w.bit_length():v^=w<<(v.bit_length()-w.bit_length())
        v,w=w,v
    k=v.bit_length()-1
    if p in (311,3067):
        b={311:31,3067:511}[p]
        u=(1<<b)^1
        while u.bit_length()>=v.bit_length():u^=v<<(u.bit_length()-v.bit_length())
        assert u==0 and d%b==0 and d>b
    if m==1:return k,1
    D=[(int(n_order(2,e)),e) for e in divisors(m)[1:]]
    M={1:0}
    for cost,e in sorted(D):
        for j,t in list(M.items()):
            a=lcm(e,j);M[a]=min(M.get(a,10**9),t+cost*(B+1 if j==1 else 1))
    return k,M[m]
if __name__=='__main__':
    R=[(p,*test(p)) for p in primerange(79,5000)]
    print(len(R),sum(k==0 for p,k,t in R),sum(k<t for p,k,t in R))
    print([(p,k,t) for p,k,t in R if k>=t][:25])
