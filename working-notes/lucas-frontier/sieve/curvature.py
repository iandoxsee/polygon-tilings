from functools import cache
from math import isqrt
from sys import argv


class Space:
    """Row operations pivot on the *lowest* occupied bit."""
    def __init__(self, rows):
        self.pivots = {}
        for x in rows:
            self.add(x)

    def remainder(self, x):
        while x:
            bit = x & -x
            if bit not in self.pivots:
                break
            x ^= self.pivots[bit]
        return x

    def add(self, x):
        r = self.remainder(x)
        if r:
            self.pivots[r & -r] = r

    def __len__(self):
        return len(self.pivots)


def audit(p, verbose=False):
    d = (p - 1) // 2
    phi = (1 << p) - 1
    one = phi ^ 1
    mask = (1 << d) - 1

    def tr(i):
        return (1 << (i % p)) ^ (1 << (-i % p))

    def standard(x):
        return x ^ phi if x & 1 else x

    def fold(x):
        return (x & phi) ^ (x >> p)

    def mul(x, y):
        acc = 0
        while y:
            b = y & -y
            acc ^= x << (b.bit_length() - 1)
            y ^= b
        return fold(acc)

    def square(x):
        return mul(x, x)

    @cache
    def inverse(x):
        a, b, u, v = x, phi, 1, 0
        while a:
            if a == 1:
                y = standard(u)
                assert mul(x, y) == one
                return y
            j = a.bit_length() - b.bit_length()
            if j < 0:
                a, b, u, v, j = b, a, v, u, -j
            a ^= b << j
            u ^= v << j
        raise ZeroDivisionError

    def digit(terms):
        # (sigma(v)-v^2)/2. Every pair of distinct monomials contributes
        # once, and each monomial with coefficient -1 contributes its square.
        seen = num = 0
        for i, sign in terms:
            i %= p
            num ^= fold(seen << i)
            if sign < 0:
                num ^= 1 << ((2*i) % p)
            seen ^= 1 << i
        return mul(standard(num), square(inverse(standard(seen))))

    def folded(i):
        a = i % p
        return p-a if a > d else a

    cycles = []
    unused = set(range(1, d+1))
    while unused:
        a = min(unused)
        cycle = []
        while a in unused:
            cycle.append(a)
            unused.remove(a)
            a = folded(2*a)
        assert a == cycle[0]
        cycles.append(cycle)
    fixed = [sum(tr(i) for i in orbit) for orbit in cycles]

    def artin(b):
        val = 0
        for orbit in cycles:
            flag = 1
            for i in orbit:
                flag ^= (b >> i) & 1
                if flag:
                    val ^= tr(i)
            if flag != 1:
                return None
        assert square(val) ^ val == b
        return val

    def signs(condition):
        return sum(1 << (i-1) for i in range(1, d+1) if condition(i))

    units = [(digit([(0, -1)]), mask)]
    for h in range(1, d):
        x = digit((i, 1) for i in range(-h, h+1))
        s = signs(lambda i: i*(2*h+1) % (2*p) > p)
        units.append((x, s))

    def times(*xs):
        a=one
        for x in xs:a=mul(a,x)
        return a
    def plus(xs):
        a=0
        for x in xs:a^=x
        return a
    def root(x):return sum(tr(k) for k in range(1,d+1) if x>>folded(2*k)&1)
    def signshift(s,h):return signs(lambda i:(s>>(folded(h*i)-1))&1)
    def shift(x,h):return sum(tr(k*h) for k in range(1,d+1) if x>>k&1)
    H,r,gamma={277:(23,23,113),349:(29,29,64),163:(27,3,8),397:(33,3,27),491:(35,5,128)}[p]
    tau=pow(gamma,H//r,p)
    assert len({folded(pow(gamma,i,p)) for i in range(d)})==H
    print(p,'degree',d,'places',len(fixed))
    def project(h):return [(a^shift(a,h),s^signshift(s,h)) for a,s in units]
    for h,n in [(gamma,H),(tau,r)]:
        rank=len(Space(a for a,s in project(h)))
        print('projection',n,rank,d-d//n)
        assert rank==d-d//n
    image=Space(a|(s<<p) for a,s in project(gamma))
    x=square(tr(1));v=x^shift(x,gamma)
    hits=[j for j in range(d+1) if not image.remainder(v|((((1<<j)-1)^signshift((1<<j)-1,gamma))<<p))]
    print('twice odd',hits)
    assert not hits
    I=[folded(y*pow(tau,i,p)) for y in (1,{277:5,349:2}.get(p,gamma)) for i in range(r)]
    assert len(set(I))==2*r
    print(I)
    g=r-1
    f=I[-1]
    def diff(i,j):return tr(i)^tr(j)
    def digit_diff(i,j):return mul(tr(j),inverse(diff(i,j)))
    def twist(i,c):
        if c==0:return one,0,0
        if c==3:return tr(i),square(inverse(tr(i))),signs(lambda j:4*folded(i*j)>p)
        x=tr(i)
        return x^one,digit([(0,1),(i,c),(-i,c)]),signs(lambda j:3*folded(i*j)>p if c==1 else 6*folded(i*j)<p)
    def run(c,at_infinity):
        u,du,su=one,0,0
        for i in I:
            a,b,t=twist(i,c)
            u=mul(u,a);du^=b;su^=t
        B=times(u,*(diff(f,i) for i in I[:-1]))
        db=du^plus(digit_diff(f,i) for i in I[:-1])
        E=[mul(B,inverse(diff(i,f))) for i in I[:-1]]
        de=[db^digit_diff(i,f) for i in I[:-1]]
        m=len(E)


        def packed(xs):return sum(x<<(p*j) for j,x in enumerate(xs))
        def fd(x):
            y2=times(*(x^e for e in E))
            return root(y2),mul(y2,plus(inverse(x^e) for e in E))
        def tangent(x,t):
            vec=[]
            for j in range(g):
                vec.append(t)
                t=mul(t,x)
            return packed(vec)
        orders=[]
        for j in range(1,d+1):
            bneg=(su>>(j-1)&1) ^ (sum(folded(f*j)>folded(i*j) for i in I[:-1])%2)
            o=sorted(range(m),key=lambda t:(folded(I[t]*j)<folded(f*j),folded(I[t]*j)))
            if bneg:o.reverse()
            orders.append(o)
        table={}
        for a,s in project(tau):
            while a and (k:=a.bit_length()) in table:
                x,y=table[k];a^=x;s^=y
            if a:table[a.bit_length()]=a,s
            else:assert not s
        def residual(entries):
            constraints=0
            out=[]
            for k,a in enumerate(entries):
                s=0;b=0
                while a:
                    if a.bit_length() in table:
                        x,y=table[a.bit_length()];a^=x;s^=y
                    else:
                        x=1<<(a.bit_length()-1);b^=x;a^=x
                out.append(b)
                for j,o in enumerate(orders):
                    if (s>>j)&1:constraints^=1<<(d*((o.index(k)+1)//2)+j)
            return packed(out)|(constraints<<(p*m))
        tors=Space([])
        for i in range(m):
            entries=[0 if j==i else db^digit_diff(I[j],I[i])^digit_diff(I[j],f)^digit_diff(I[i],f) for j in range(m)]
            entries[i]=plus(entries)
            for z in fixed:tors.add(residual(mul(z,t) for t in entries))
        assert len(tors)==2*g*len(fixed)
        import subprocess
        count=d*g+35
        data=subprocess.check_output(['./points',str(p),str(len(cycles[0])),str(g),str(count),'1630'],
                input=b''.join(v.to_bytes(64,'little') for v in E+de))
        stride=(d+64)//64*8
        size=(1+g+m)*stride
        assert len(data)==count*size
        basis={};values=[]
        for i in range(count):
            off=i*size+stride
            v=int.from_bytes(data[off:off+stride*g],'little')
            values.append(int.from_bytes(data[off+stride*g:off+stride*(g+m)],'little'))
            a=1<<i
            while v and (k:=v.bit_length()) in basis:
                x,y=basis[k];v^=x;a^=y
            if v:basis[v.bit_length()]=v,a
        def obstruction(w):
            v=sum(((w>>(p*j))&((1<<(d+1))-1))<<(stride*8*j) for j in range(g))
            a=0
            while v:
                x,y=basis[v.bit_length()];v^=x;a^=y
            val=plus(x for j,x in enumerate(values) if a>>j&1)
            def lift(t):
                return sum(tr(i) for i in range(1,d+1) if t>>i&1)
            return residual(lift(val>>(j*stride*8)) for j in range(m))
        center=one if abs(c)==1 else 0
        x0=0 if at_infinity else mul(B,inverse(center^tr(f)))
        D=B if at_infinity else mul(B,square(inverse(center^tr(f))))
        y0,dy=fd(x0)
        assert y0
        assert len(basis)==g*(d-2*len(fixed))
        deep=tangent(x0,mul(D,inverse(y0)))
        J=artin(times(dy,D,inverse(square(y0))))
        if J is not None:
            for bit in fixed:
                if mul(bit,J)==bit:J^=bit
            shallow=tangent(x0,times(D,inverse(y0),inverse(one^J)))
        else:shallow=None
        if at_infinity:centerL=[v^one for v in de]
        else:centerL=[one^db^twist(i,c)[1]^twist(f,c)[1]^digit_diff(i,f) for i in I[:-1]]
        assert not plus(centerL)
        sync=Space(tors.pivots.values())
        allmove=0
        for e in fixed:
            col=residual(mul(e,x) for x in centerL)
            sync.add(col);allmove^=col
        assert not tors.remainder(allmove)
        full=len(sync)-len(tors)==len(fixed)-1
        def check(v,span):
            try:return 'signs' if span.remainder(obstruction(v)) else 'inconclusive'
            except KeyError:return 'local'
        assert full
        result=check(deep,tors) if full else 'mixed'
        extra='skip' if c==0 and not at_infinity else 'no root' if J is None else check(shallow,sync)
        assert result!="inconclusive" or (p in (277,349) and not at_infinity and c in (0,3))
        assert extra!="inconclusive"
        print(c,at_infinity,'tors',len(tors),'move',len(sync)-len(tors),'span',len(basis),result,extra,flush=True)

        A=[inverse(tr(i)) for i in I]
        S=plus(A)
        assert result=='inconclusive'
        assert times(dy,D,inverse(square(y0)))==S==one
        cross=plus(mul(x,y) for i,x in enumerate(A) for y in A[:i])
        Delta=root(cross^one)^A[-1]
        q=mul(D,inverse(y0))
        vec=[]
        v=one
        for i in range(g):
            vec.append(mul(q,mul(v,Delta^(A[-1] if i%2 else 0))))
            v=mul(v,x0)
        for t in (packed(vec),packed(vec)^deep):assert check(t,tors)=='signs'
        print('S reduces to one, first allowed, second excluded for both bits',flush=True)
    run(0,False)
if __name__=='__main__':
    if not __debug__:raise SystemExit("Run without -O")
    for arg in argv[1:] or ['277','349']:
        assert arg in ('277','349')
        audit(int(arg))
