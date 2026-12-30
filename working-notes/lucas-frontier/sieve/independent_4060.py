"""Independent verification at indices 40 and 60. Python 3.10+, assertions enabled.
By default read only the abscissa table from forty-sixty.gp in this directory.
Alternatively pass a path to that GP file. No GP commands are executed.
"""
from fractions import Fraction as Fr
from itertools import product
from math import prod, gcd, isqrt
from pathlib import Path
from sys import argv

assert __debug__

class A(tuple):
    def __new__(cls,*v):
        return tuple.__new__(cls,v+(0,)*(4-len(v)))
    def __add__(x,y):
        if not isinstance(y,A): y=A(y)
        return A(x[0]+y[0],x[1]+y[1],x[2]+y[2],x[3]+y[3])
    __radd__=__add__
    def __neg__(x):
        return A(-x[0],-x[1],-x[2],-x[3])
    def __sub__(x,y): return x+(-y)
    def __rsub__(x,y): return -x+y

    def __mul__(x,y):
        if not isinstance(y,A):
            return A(x[0]*y,x[1]*y,x[2]*y,x[3]*y)
        a,b,c,d=x
        i,j,k,l=y
        z4=b*l+c*k+d*j
        z5=c*l+d*k
        z6=d*l
        return A(a*i+z4*r4[0]+z5*r5[0]+z6*r6[0],
                 b*i+a*j+z4*r4[1]+z5*r5[1]+z6*r6[1],
                 c*i+b*j+a*k+z4*r4[2]+z5*r5[2]+z6*r6[2],
                 d*i+c*j+b*k+a*l+z4*r4[3]+z5*r5[3]+z6*r6[3])
    __rmul__=__mul__
    def __pow__(x,n):
        assert n>=0
        z=A(1)
        while n:
            if n%2:z=z*x
            n//=2
            x=x*x
        return z
    def __mod__(x,m):
        return A(*(int(v)%m if v.denominator==1 else v.numerator*pow(v.denominator,-1,m)%m for v in x))

def modpow(x,n,m):
    out=A(1)
    while n:
        if n%2:out=out*x%m
        x=x*x%m
        n//=2
    return out

def integral(x):
    assert all(v.denominator==1 for v in x)
    return A(*map(int,x))


def setup(level):
    global r4,r5,r6,a,b,c,d,roots,places,primes,units
    c=A(0,1)
    if level==20:
        r4=(-1,8,-19,12)
        a,b,d=A(64,-257,188,-16),A(8,-35,34,-3),A(-60,291,-222,19)
        places=[2562714,3149040,12129600,102158645]
        # Prime, generator, irreducible polynomial of the residue of c.
        primes=[(2,A(-35,155,-117,10),(1,1,1)), (5,A(-6,19,-12,1),(2,1))]
    else:
        assert level==30
        r4=(-1,7,-14,8)
        a,b,d=A(-1,6,-1),A(16,-48,31,-4),A(-7,41,-30,4)
        places=[2527617,4526819,15111703,57833861]
        primes=[(3,A(-15,55,-38,5),(2,2,1)),(5,A(-4,14,-8,1),(3,1)),(2,A(2),(1,1,0,0,1))]
    def shift(z):
        return tuple(t+z[3]*r for t,r in zip((0,*z[:3]),r4))
    r5=shift(r4)
    r6=shift(r5)
    roots=(c,a,b,d)
    assert len(set(roots))==4 and all(poly(t)==A() for t in roots)
    units=[A(-1),c,c-1,b-1]
    assert all(abs(norm(v))==1 for v in units)
    assert all(abs(norm(z))==1 for z in roots)
    assert all(poly(j)%3 for j in range(3))
    assert prod(z-1 for z in roots)==A(1)


def poly(t):
    return t**4-sum(v*t**j for j,v in enumerate(r4))


def conjugates(z):
    return [sum(z[j]*v**j for j in range(4)) for v in roots]


def norm(z):
    n=prod(conjugates(z))
    assert n==A(n[0])
    return n[0]


def signat(z,r):
    l,h=Fr(r-1,10**7),Fr(r+1,10**7)
    assert l>0 and poly(l)*poly(h)<0
    lo=sum(min(v*l**j,v*h**j) for j,v in enumerate(z))
    hi=sum(max(v*l**j,v*h**j) for j,v in enumerate(z))
    assert lo>0 or hi<0
    return int(hi<0)


def signatures(z):
    return tuple(signat(z,r) for r in places)


def rem(z,g,p):
    z=list(z)
    for k in range(len(z)-1,len(g)-2,-1):
        for j in range(len(g)):
            z[k+1-len(g)+j]-=z[k]*g[j]
    return tuple(int(x)%p for x in z[:len(g)-1])


def local_class(p,pi,g):
    # Calculate square classes without idealstar or local logarithms.
    f=len(g)-1
    assert abs(norm(pi))==p**f
    inv=prod(conjugates(pi)[1:])*Fr(1,norm(pi))
    assert inv*pi==A(1) and not any(rem(pi,g,p))
    # The entire polynomial is the indicated power of one factor.
    F=[1]
    for _ in range(4//f):
        v=[0]*(len(F)+f)
        for j,b0 in enumerate(F):
            for i,a0 in enumerate(g):
                v[i+j]+=a0*b0
        F=v
    assert [x%p for x in F]==[(-x)%p for x in r4]+[1]
    # Distinct residue representatives: constants for linear g, pairs
    # for quadratic g. The unramified quartic is x^4+x+1 modulo 2.
    if f==2:
        assert all(sum(v*i**j for j,v in enumerate(g))%p for i in range(p))
    if f==4:
        assert p==2 and g==(1,1,0,0,1)
    def reduce(z):
        if p!=2:
            return rem(z,g,p)
        if f==4:
            return z%8
        # Modulo 4*pi. First four coefficients modulo 4,
        # then the remaining coefficient vector divided by 4, modulo pi.
        low=z%4
        return tuple(low)+rem([(x-y)//4 for x,y in zip(z,low)],g,p)
    squares=[v for z in product(range(4 if p==2 else p),repeat=4)
             if any(rem(z,g,p)) for v in (A(*z)**2,)]
    squares=list({reduce(s):s for s in squares}.values())
    assert len(squares)==({2:24,4:120}[f] if p==2 else (p**f-1)//2)
    def cls(z):
        assert z!=A()
        while any(v.denominator!=1 for v in z):
            assert all((v.denominator & (v.denominator-1))==0 for v in z)
            z=z*4
        z=integral(z)
        k=0
        while not any(rem(z,g,p)):
            k+=1
            z=integral(z*inv)
        z=z%(8 if p==2 else p)
        return k%2,min(reduce(z*s) for s in squares)
    return cls


def subsets(seq):
    out=[A(1)]
    for z in seq:
        out.extend([s*z for s in out])
    return out


def verify_units(level):
    U=subsets(units)
    sq={A(*x)**2%8 for x in product(range(4),repeat=4)}
    # Each nonsquare candidate is detected by signs or by the mod-8 test.
    assert [i for i,z in enumerate(U) if sum(signatures(z))==0 and z%8 in sq]==[0]
    expected={20:[[2],[3],[0],[4]],30:[[1,2],[],[1,2],[4,7]]}[level]
    for (h,R),target in zip([(1,0),(1,4),(4,1),(1,1)],expected):
        assert [i for i,z in enumerate(U) if (h*c-R)*z%8 in sq]==target


def check_rank(T,rows,local,bound):
    r,t=T*(a-b),T*(a-d)
    for z in (r,t,t-r):
        n=abs(norm(z))
        assert n
        for p,_,_ in primes:
            while n%p==0:n//=p
        assert n==1
    glob=subsets(units+[pi for p,pi,g in primes])
    # Obtain sign options from the leftmost root at each place.
    options=[]
    for place in places:
        sr,st,sd=(signat(x,place) for x in (r,t,t-r))
        left='t' if st and sd else ('r' if sr else '0')
        options.append({(0,0),(int(left!='0'),int(left!='r'))})
    signs={x:signatures(x) for x in glob}
    pairs=[(x,y) for x,y in product(glob,repeat=2) if
           all((ex,ey) in S for ex,ey,S in zip(signs[x],signs[y],options))]
    sizes=[len(pairs)]
    for (p,pi,g),cls in zip(primes,local):
        basis=[(A(1),A(1))]
        dim=6 if p==2 else 2
        for _ in range(dim):
            x=next(rows)
            assert cls(x*(x-r)*(x-t))==cls(A(1))
            basis.extend([(z*x,w*(x-r)) for z,w in basis])
        span={(cls(z),cls(w)) for z,w in basis}
        assert len(span)==2**dim
        lut={x:cls(x) for x in glob}
        pairs=[(x,y) for x,y in pairs if (lut[x],lut[y]) in span]
        sizes.append(len(pairs))
    print("T",T,"candidate counts",sizes,"rank bound",bound)
    assert len(pairs)==2**(bound+2)


def rank_all():
    filename=Path(argv[1]) if len(argv)>1 else Path(__file__).with_name("forty-sixty.gp")
    table=filename.read_text().split("inputs=[",1)[1].split("];",1)[0]
    rows=iter([A(*map(Fr,w.strip(",[]").split(","))) for w in table.splitlines() if w.startswith("[")])
    for level in [20,30]:
        setup(level)
        verify_units(level)
        local=[local_class(*args) for args in primes]
        twists=[(A(1),1),(c,1),(c-1,2)] if level==20 else [(c,2),(c-1,2),(A(-1),1),(c*(1-c),1)]
        for t,bound in twists:check_rank(t,rows,local,bound)
    assert next(rows,None) is None


def factors(p):
    # Idempotents for primes of the coefficient field above p, lifted to p^2.
    poly_f=[-v for v in r4]+[1]
    assert not any(not any(rem(poly_f,(j,1),p)) for j in range(p))
    fac=[(i,j,1) for i,j in product(range(p),repeat=2) if not any(rem(poly_f,(i,j,1),p))]
    if not fac:return [A(1)]
    assert p==19 and len(fac)==2
    left,right=fac
    e=next(v for i,j in product(range(p),repeat=2) for v in [A(*right)*A(i,j)]
           if rem(v,left,p)==(1,0))
    e=(3*e**2-2*e**3)%(p*p)
    assert (e*e-e)%(p*p)==A()
    return [e,(1-e)%(p*p)]


def inv(x,p):
    # The residue degrees are two or four.
    out=modpow(x,p*(p**4-1)-1,p*p)
    assert x*out%(p*p)==A(1)
    return out


def divisors(n):
    i=2
    while n>1:
        if n%i==0:
            yield i
            n//=i
        else:i+=1


def multiply(x,y,n,P,Q,p,e,exact):
    # Jacobian coordinates X/Z^2,Y/Z^3. For the order search, work mod p.
    # When n equals the reduction order, retain the first infinitesimal digit.
    m=p*p if exact else p
    O=(A(1),A(1),A())
    def zero(z):return z*e%p==A()
    def double(v):
        X,Y,Z=v
        S=4*X*Y**2
        L=3*X**2+2*P*X*Z**2+Q*Z**4
        Z1=2*Y*Z%m
        X1=(L**2-P*Z1**2-2*S)%m
        Y1=(L*(S-X1)-8*Y**4)%m
        return X1,Y1,Z1
    def add(v):
        X,Y,Z=v
        if zero(Z):
            assert not exact
            return x,y,A(1)
        H=x*Z**2-X
        R=y*Z**3-Y
        if zero(H) and zero(R):
            assert not exact
            return double(v)
        Z1=Z*H%m
        X1=(R**2-P*Z1**2-H**2*(X+x*Z**2))%m
        Y1=(R*(X*H**2-X1)-Y*H**3)%m
        return X1,Y1,Z1
    v=x,y,A(1)
    for bit in bin(n)[3:]:
        if zero(v[2]):
            assert not exact
            v=O
        else:
            v=double(v)
        if bit=='1':v=add(v)
    X,Y,Z=v
    assert not zero(Y) or not zero(Z)
    assert ((Y*Y-X*(X**2+P*X*Z**2+Q*Z**4))*e)%m==A()
    return v


def run_local(level,p,M,kind,point_data,expect,discs):
    setup(level)
    m=p*p
    idem=factors(p)
    assert M%p
    twists=[[A(1)]*4,[c]*4,[z-1 for z in roots],[A(-1)]*4,[z*(1-z) for z in roots]][kind]
    T=twists[0]
    # For the constant multiplier c, c^4 replaces the product-one rule.
    assert kind==1 or prod(twists)==A(1)
    P,Q=T*(b+d-2*a),T*T*(a-b)*(a-d)
    inv(T*Q*(P**2-4*Q),p)
    assert all(y*y==x*(x*x+P*x+Q) for x,y in point_data)
    P,Q=P%m,Q%m
    orders={}
    def log(x,y):
        x,y=x%m,y%m
        assert (y*y-x*(x*x+P*x+Q))%m==A()
        z=A()
        for idx,e in enumerate(idem):
            key=(x%p,y%p,idx)
            if key not in orders:
                n=M
                for d in divisors(M):
                    v=multiply(x,y,n//d,P,Q,p,e,False)
                    if v[2]*e%p==A():n//=d
                orders[key]=n
            n=orders[key]
            X,Y,Z=multiply(x,y,n,P,Q,p,e,True)
            assert Z*e%p==A()
            param=-X*Z*e*inv(Y*e+(1-e),p)%m
            assert param%p==A()
            z+=A(*(j//p for j in param))*(M//n)
        return z%p
    logs=[log(x,y) for x,y in point_data]
    span={sum(v*z for v,z in zip(logs,coeffs))%p for coeffs in product(range(p),repeat=len(logs))}
    assert len(span)==p**len(logs)
    assert all(any((T*z*z%p)[1:]) for z in span if z!=A())
    sq={}
    for row in product(range(p),repeat=4):
        z=A(*row)
        sq.setdefault(z*z%p,[]).append(z)
    found=[]
    count=0
    for u in range(p):
        values=[w*(u+h)%p for h,w in zip(roots,twists)]
        for y in values:inv(y,p)
        if not all(y in sq for y in values):continue
        rx=T*(a+u)%p
        rhs=rx*(rx**2+P*rx+Q)%p
        assert len(sq[rhs])==2**len(idem)
        for y in sq[rhs]:
            count+=1
            delta=M*T*inv(2*y,p)%p
            for j in range(p):
                x=T*(a+u+p*j)%m
                target=x*(x*x+P*x+Q)%m
                yy=(y+(target-y*y)*inv(2*y,p))%m
                val=log(x,yy)
                if j==0:base=val
                assert val==(base+j*delta)%p
                if val in span:
                    assert delta not in span
                    found.append((u+p*j,y))
    print("level",level,"T",T,"logs",logs,"discs",count,"coordinates",sorted({x for x,y in found}))
    assert discs==count and {x for x,y in found}==expect
    allowed={-i*i%m for i in range(m)}
    actual={(x,y) for x,y in found if x in allowed}
    if kind==0:
        pred=[(-Fr(1,4),point_data[0][1])]
    elif kind==1:
        pred=[(0,-c)]
        if level==30:pred.append((-Fr(1,4),point_data[1][1]))
    elif kind==2:
        pred=[(-1,T)]
    else:pred=[]
    assert all((T*(x+a))*(T*(x+b))*(T*(x+d))==y*y for x,y in pred)
    assert actual=={(x.numerator*pow(x.denominator,-1,m)%m,s*y%p) for x,y in pred for s in (1,-1)}


def all_discs():
    setup(20)
    run_local(20,7,2420,0,[(a-Fr(1,4),A(56,-238,176,-15)*Fr(1,8))],{12},8)
    run_local(20,7,2420,1,[(c*a,-c)],{0},8)
    run_local(20,13,28772,2,[
        (A(-47,191,-140,12),A(-1,0,2,-1)),
        (A(-47,192,-141,12),A(1,-1))],{67,168},16)
    setup(30)
    run_local(30,19,2688,1,[(c*a,-c),(c*(a-Fr(1,4)),A(4,-13,8,-1)*Fr(1,8))],{0,90},16)
    run_local(30,17,83588,2,[
        (A(2,-8,7,-1), A(1,-1)),
        (A(58,-179,116,-15), A(222,-676,434,-56))],{250,288},20)
    run_local(30,13,28788,3,[(A(65,-199,125,-16),A(255,-772,496,-64))],{161},12)
    run_local(30,7,2448,4,[(A(0,1,-4,1),A(1,-6,8,-3))],set(),10)


def omitted():
    r=61681
    assert all(r%l for l in range(2,isqrt(r)+1))
    assert 2**16-2**12+2**8-2**4+1==r
    J=[i for i in range(20) if gcd(i,40)==1]
    candidates=list(range(9))
    for j in (3,7,9):
        z=pow(2,(1-j)//2,r)*(2**j-1)%r
        candidates=[k for k in candidates if
                   pow(z,(r-1)//2,r)==(-1)**sum(i*j//40 for i in J[:k])%r]
    assert not candidates


if __name__=="__main__":
    omitted()
    rank_all()
    all_discs()
    print("Independent tests completed.")
