"""Independent small-window check via the real trace basis and one circular unit."""
from math import isqrt


def check(p):
    assert p%24==17 and all(p%j for j in range(2,isqrt(p)+1))
    d=p//2
    # Orbit coordinates ordered by powers of 3.
    fold=lambda i:min(i%p,-i%p)
    I=[fold(pow(3,j,p)) for j in range(d)]
    assert len(set(I))==d
    signs=sum((3*k>p)<<j for j,k in enumerate(I))
    digits=sum((k%3==1)<<j for j,k in enumerate(I))
    mask=(1<<d)-1

    def shift(x,j):
        j%=d
        return ((x>>j)|(x<<(d-j)))&mask
    def cyclic(x,y):
        z=0
        for i in range(d):
            if x>>i&1:
                z^=shift(y,-i)
        return z
    def inverse(x):
        u,v,a,b=x,(1<<d)^1,1,0
        while u!=1:
            assert u
            if u.bit_length()<v.bit_length():
                u,v,a,b=v,u,b,a
            t=u.bit_length()-v.bit_length()
            u^=v<<t
            a^=b<<t
        a=(a&mask)^(a>>d)
        assert cyclic(a,x)==1
        return a
    si=inverse(signs)
    beta=cyclic(sum((si>>j&1)<<((-j)%d) for j in range(d)),digits)
    assert all((beta&shift(digits,-i)).bit_count()%2==(signs>>i&1) for i in range(d))
    assert cyclic(inverse(digits),digits)==1
    print('certificate',p,hex(si),hex(beta))
    K=(1<<p)-1
    one=K^1
    def mul(x,y):
        a=0
        while x:
            j=(x&-x).bit_length()-1
            a^=(y<<j&K)^(y>>(p-j))
            x&=x-1
        return a^(K if a&1 else 0)
    def eta(i): return (1<<(i%p))^(1<<(-i%p))
    def s(i):return sum(1<<(i*k%p) for k in range(1,p,2))
    f=next(k for k in range(1,d) if fold(1<<k)==1)
    assert d==4*f and f%2==0
    masks=[sum(eta((3**i)<<k) for k in range(f)) for i in range(4)]
    # Multiply E_3's f conjugates over the integers modulo 8.
    # Check N^2 = 1 mod 16 for a local odd integer N by first
    # reconstructing a=(N-1)/2 mod 4, then a+a^2 mod 4.
    u=[1]+[0]*(p-1)
    for j in range(f):
        i=pow(2,j,p)
        u=[(u[t]+u[t-i]+u[(t+i)%p])%8 for t in range(p)]
    u[0]-=1
    assert all((z-u[0])%2==0 for z in u)
    a=[(z-u[0])//2%4 for z in u]
    w=[(a[t]+sum(a[j]*a[t-j] for j in range(p)))%4 for t in range(p)]
    assert len(set(w))==1
    print('second norm bits vanish')
    def to_cyclic(z):
        return sum((z>>k&1)<<j for j,k in enumerate(I))
    def norm(z):
        return sum((to_cyclic(z&m).bit_count()%2)<<j for j,m in enumerate(masks))
    def sq(z): return mul(z,z)
    for i,x in enumerate((eta(1),s(1)^s(3),s(1)^s(2))):
        t=norm(mul(x,sq(x)^sq(sq(sq(x)))))
        print('lag',i,t)
        assert t
    R=s(3)^s(5)^s(6)^s(10)
    T=s(7)^s(9)^s(2)^s(6)
    odd=s(1)^s(3)
    F=odd^sq(odd)^sq(sq(odd))^sq(sq(sq(odd)))
    for i,z in enumerate([0,F,F^sq(F)]):
        cols=[to_cyclic(mul(w,t)) for t in [R^T,R^z] for w in masks[:3]]
        J=[1,2,3,5,6,9] if i==0 and p==1601 else range(1,7)
        logs=[I.index(j) for j in J]
        rows=[sum((((beta&shift(x,-k)).bit_count())%2)<<l for l,x in enumerate(cols)) for k in logs]
        assert all(any((j&x).bit_count()%2 for x in rows) for j in range(1,64))
        print(i,logs,rows)


if __name__=='__main__':
    assert __debug__
    for p in [1601,1889]:
        check(p)
