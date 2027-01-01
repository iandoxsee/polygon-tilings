"""Independent direct test of the two obstructions from quartet-infinity.md."""
from math import isqrt
from itertools import combinations

def run(p):
    d = p//2
    mask = (1<<p)-1
    def fold(i): return min(i%p, (-i)%p)
    def eta(i): return (1 << (i%p)) ^ (1 << (-i%p))
    def norm(a): return a ^ (mask if a >> (p-1) else 0)
    def mul(a,b):
        c=0
        while a:
            t=a & -a
            c ^= b << (t.bit_length()-1)
            a ^= t
        return norm((c & mask) ^ (c>>p))
    def sq(a): return mul(a,a)
    def inv(a):
        b,w,v=mask,1,0
        while a!=1:
            assert a
            if a.bit_length()<b.bit_length():
                a,b,w,v=b,a,v,w
            s=a.bit_length()-b.bit_length()
            a ^= b<<s
            w ^= v<<s
        return norm(w)
    def div(a,b):return mul(a,inv(b))
    aspiv={}
    def asroot(a):
        x=0
        while a:
            v,w=aspiv[a.bit_length()]
            a ^= v
            x ^= w
        return x
    if len({fold(pow(2,j,p)) for j in range(d)})<d:return
    piv={}
    for i in range(d+1):
        w = norm(inv(sq(eta(i)))) if i else 1
        s = int(not i or 4*i>p)
        while w:
            k=w.bit_length()
            if k not in piv:
                piv[k]=w,s
                break
            u,t=piv[k]
            w^=u
            s^=t
    if len(piv)!=d:return
    for k in range(1,d+1):
        w=norm(eta(k))
        v=sq(w)^w
        while v:
            j=v.bit_length()
            if j not in aspiv:
                aspiv[j]=v,w
                break
            u,t=aspiv[j]
            v^=u
            w^=t
    def sign(a):
        s=0
        while a:
            w,t=piv[a.bit_length()]
            a^=w
            s^=t
        return s
    def test(tags,shallow):
        h,k,l,g=map(fold,tags)
        a,b,c,e=map(lambda i:norm(eta(i)),(h,k,l,g))
        r=mul(a^c,b^e)
        t=mul(a^e,b^c)
        dr=div(c,a^c)^div(e,b^e)
        dt=div(e,a^e)^div(c,b^c)
        ds=div(b,a^b)^div(e,c^e)
        sr=(h>l)^(k>g)
        st=(h>g)^(k>l)
        ss=(h>k)^(l>g)
        assert sign(dr)==sr and sign(dt)==st and sign(ds)==ss
        if shallow:
            S=a^b^c^e
            w=asroot(S)
            assert sq(w)^w==S
            scale=sq(inv(w^1))
            r,t=mul(r,scale),mul(t,scale)
        i,j=asroot(r),asroot(t)
        assert sq(i)^i==r and sq(j)^j==t
        x=r^t^mul(sq(i),dr)^mul(sq(j),dt)
        y=t^mul(sq(i),1^dr)^mul(sq(i^j),1^ds)
        if not sr and not st:return sign(x)
        assert sr and ss
        return sign(y)
    if p>=67:
        m=max(n for n in range(p%4,p,4) if 9*n<p)
        u=(p-3*m)//2
        assert p<18*m
        outcomes=[test([k*i for i in [1,3,11,13]],False)
                  for j in (m,2*m,u,3*u-p) for k in [j*pow(4,-1,p)%p]]
        assert sum(outcomes)%2==1, (p,outcomes)
    if p>20:
        assert test([1,2,4,8],True),p
    if p<67:
        for shallow in (False,True):
            print(p,'shallow' if shallow else 'deep',
                  next(idx for idx in combinations(range(1,d+1),4) if test(idx,shallow)))
    return True

if __name__ == '__main__':
    matches=[p for p in range(19,500,2)
             if all(p%i for i in range(2,isqrt(p)+1)) and run(p)]
    print('Qualified primes through 499:',len(matches))
    print('Four deep rows checked:',sum(p>=67 for p in matches))
    print('Shallow quartet checked:',sum(p>20 for p in matches))
