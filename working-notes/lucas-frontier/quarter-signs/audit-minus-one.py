"""Two odd centers. Cyclotomic algebra conventions from audit-zero-signs.py."""
from math import isqrt
from functools import cache


def indices(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b


def insert(piv,x,y):
    while x:
        k=x.bit_length()
        if k not in piv:
            piv[k]=x,y
            return
        a,b=piv[k]
        x^=a
        y^=b
    # Sign readout is used only if the square matrix has full rank.


def check(p):
    assert p%24==17 and all(p%i for i in range(2,isqrt(p)+1))
    d=p//2
    I=range(1,d+1)
    allbits=(1<<d)-1
    one=(1<<p)-2
    def fold(i):
        return min(i%p,-i%p)
    def eta(i):
        return (1<<(i%p))^(1<<(-i%p))
    def mul(x,y):
        v=0
        for j in indices(y):
            v^=(x<<j & (one+1))^(x>>(p-j))
        return v^(one+1 if v&1 else 0)
    @cache
    def s(i):
        return sum(1<<(i*j%p) for j in range(1,p,2))


    masks=[]
    todo=set(I)
    while todo:
        a=min(todo)
        w=0
        while a in todo:
            todo.remove(a)
            w |= eta(a)
            a=fold(2*a)
        masks.append(w)
    f=d//len(masks)
    def trace(x):
        return sum(((x&w&((1<<(d+1))-1)).bit_count()%2)<<i for i,w in enumerate(masks))
    @cache
    def X(i):return s(i)^s(3*i)
    def L(i,j):return s(i+j)^s(i-j)
    def digit(*args):
        w=0
        for j in args:w^=s(j)^s(2)
        return w
    # A single quartet for both centers. Compare direct probes and full sign rank.
    labels=(2,3,4,6)
    a,b,c,e=labels
    A,B,C,E=map(X,labels)
    terminal=trace(mul(A^B,C^E)),trace(mul(C^B,A^E))
    n=p//24
    two=len(masks)==2
    if two:
        assert terminal[1]==0
        assert terminal[0].bit_count()%2==int(p%72==65)
        X5=mul(X(1),X(4))
        assert trace(X5)==0
        assert X5==sum(1<<j for j in range(1,p) if j%24 in (1,3,4,5,12,13,14,16,18,20,21,23))
    # Matrix on the two aggregates of places, for even r.
    squares={i*i%p for i in I}
    sqmask=sum(eta(i) for i in I if i in squares)
    def project(v):
        return tuple((v&w&((1<<d+1)-1)).bit_count()%2 for w in (sqmask,sqmask^one))
    def scalar(z):
        x,y=project(z)
        assert x==y
        return x
    if two:
        H=X(2)^X(3)^X(4)^X(5)
        R=L(2,4)^L(3,5)^H^mul(H,H)
        RT=L(2,4)^L(3,5)^L(2,5)^L(3,4)
        RS=L(2,4)^L(3,5)^L(2,3)^L(4,5)
        u,v=digit(1,3,4,8,18,24),digit(1,3,4)
        assert scalar(mul(u,RT)^mul(v,R^one))==n%2
        assert scalar(mul(u,R)^mul(v,RS))==1
        x0,y0=RT,R^one
        if n%2:x0,y0=x0^R,y0^RS
        term5=trace(mul(A^B,C^X(5))) or trace(mul(C^B,A^X(5)))
    results=[]
    basis={}
    insert(basis,one,allbits)
    for i in range(3,p,2):
        insert(basis,s(i)^s(1),sum(((i*j//p)%2)<<(j-1) for j in I))
    @cache
    def sign(x):
        v=0
        while x:
            u,w=basis[x.bit_length()]
            x^=u
            v^=w
        return v
    for h in (-1,1):
        H=A^B^C^E
        if h==1:H^=mul(H,H)
        R=L(a,c)^L(b,e)^H
        T=L(a,e)^L(b,c)^H
        S=L(a,b)^L(c,e)^H
        cols=[(R^T,R^one),(R,R^S)]
        if h==-1:
            aggregate=[[scalar(mul(u,x)^mul(v,y)) for x,y in cols] for u,v in
                    [(digit(8,18,24),digit(1,3,7,9)),(digit(4,10,12),0)]]
            assert aggregate[0]==[int(pow(2,p//4,p)==p-1),0] and aggregate[1][1]==1
        if two and h==-1:
            matrix=[[trace(mul(u,x)^mul(v,y)) for x,y in cols] for u,v in
                    [(digit(8,18,24),digit(1,3,7,9)),(digit(4,10,12),0)]]
            assert matrix==[[3,0],[3*(n%2),3]]
        if len(basis)<d:
            results.append(-1)
            continue
        # Least root from real order alone. Compare against torsion signatures.
        z=r=t=0
        for i in I:
            j,k,l,m=tuple(fold(i*x) for x in labels)
            u,v=(j-l)*(k-m),(j-m)*(k-l)
            if sum(6*x < (1 if h==1 else 2)*p for x in (j,k,l,m))%2:
                u,v=-u,-v
            bit=1<<(i-1)
            if min(0,u,v)==0:z|=bit
            elif min(u,v)==u:r|=bit
            else:t|=bit
        piv={}
        for x,y in cols:
            def test(w):
                s1,s2=sign(mul(w,x)),sign(mul(w,y))
                return (z&s1)^(r&s2)^(t&(s1^s2))
            assert not test(one)
            for w in masks[:-1]:insert(piv,test(w),0)
        results.append(len(piv))
    last=(-1,-1,-1)
    if two and len(basis)==d:
        a0,b0=sign(mul(sqmask,x0)),sign(mul(sqmask,y0))
        detected=0
        for i in I:
            j,k,l,m=(fold(q*i) for q in (2,3,4,5))
            u,v=(j-l)*(k-m),(j-m)*(k-l)
            if sum(6*x<p for x in (j,k,l,m))%2:u,v=-u,-v
            word=a0 if min(0,u,v)==0 else b0 if u==min(u,v) else a0^b0
            detected+=(word>>(i-1))&1
        last=(int(5 not in squares),int(bool(term5)),detected)
    return (p,f,len(masks),d-len(basis),*results,2*len(masks)-2,int(any(terminal)),int(p%72==65),*last)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    print('p f r digit_defect minus_rank plus_rank target nonzero_terminal residue65 aligned5 terminal5 surviving_mask_detected_at')
    for p in range(41,3000,24):
        if all(p%i for i in range(2,isqrt(p)+1)):
            print(*check(p),flush=True)
