"""Independent orbit, field-size and split-prime checks.
Recompute trace lists by the order recurrence, and survivor sets by bitsets."""
from math import gcd,prod
from pathlib import Path
from ast import literal_eval
from sympy import isprime, factorint, Poly, symbols, cyclotomic_poly

def prep(n):
    U=[i for i in range(1,n//2+1) if gcd(i,n)==1]
    def group(*gens):
        A={1}
        while True:
            B=A|{min(a*g%n,-a*g%n) for a in A for g in gens}
            if B==A:return A
            A=B
    return U,group

def field(n,h,k,g,p,d,r):
    U,group=prep(n)
    H=group(g)
    T={i for i in U if pow(i,(p-1)//d,p)==1}
    assert len(T)*d==len(U) and len(H)==h and H<=T
    assert max(len(group(i,g)) for i in T if i%(n//r) in (1,n//r-1))==len(T)
    assert (len(T)//h).bit_count()==1
    print(n,'cyclic inertia',len(T)//h)

def odd(n,h,k,g,degs):
    U,group=prep(n)
    H=group(g)
    assert len(H)==h and k not in H and len(group(k,g))==3*h
    T={i for i in U if all(pow(i,(p-1)//d,p)==1 for p,d in degs)}
    assert H<=T and k not in T and len(T)*prod(d for _,d in degs)==len(U)
    assert (len(T)//h).bit_count()==1
    moved=[]
    for p in factorint(n):
        m=n//p
        if not any((j*pow(p,a,m)-k)%m==0 or (j*pow(p,a,m)+k)%m==0
                   for j in T for a in range(len(U))):
            moved.append(p)
    assert moved==([3] if n in (915,921) else [])
    print(n,'odd degree',len(U)//len(T),'moved above',moved)

def traces(n):
    # Phi_n(Z) / Z^d as a polynomial in the trace
    z=symbols('z')
    F=Poly(cyclotomic_poly(n,z),z)
    d=F.degree()//2
    a,b=Poly(2,z),Poly(z,z)
    G=Poly(F.nth(d),z)
    for j in range(1,d+1):
        G+=F.nth(d+j)*b
        a,b=b,b.mul(Poly(z,z))-a
    return G.all_coeffs()

def check(n,h,k,g,aux):
    U,group=prep(n)
    H=group(g)
    assert len(H)==h
    # Identify the first primitive trace by testing orders via doubling.
    def run(l):
        assert isprime(l) and l%n in (1,n-1)
        def recur(x,j):
            if j==0:return 2,x
            u,v=recur(x,j//2)
            return ((u*v-x)%l,(v*v-2)%l) if j%2 else ((u*u-2)%l,(u*v-x)%l)
        x=next(a for a in range(3,l) if recur(a,n)[0]==2 and
               all(recur(a,n//p)[0]!=2 for p in factorint(n)))
        vals={i:recur(x,i)[0] for i in U}
        assert len(set(vals.values()))==len(U)
        parts={tuple(sorted(vals[min(i*j%n,-i*j%n)] for j in H)) for i in U}
        leg=[0]*l
        for j in range(1,l):leg[j*j%l]=1
        bits=sum(1<<j for j in range(l) if leg[j])
        mask=(1<<l)-1
        for c in [None,1,-1]:
            cand=mask
            inf=True
            for part in parts:
                pos=neg=cand
                for t in part:
                    y=(bits<<t&mask)|(bits>>(l-t))
                    if c is not None:
                        assert (c-t)%l
                        if not leg[(c-t)%l]:y^=mask^(1<<t)
                    pos&=y|(1<<t)
                    neg&=mask^y
                cand=pos|neg
                inf &= c is None or len({leg[(c-t)%l] for t in part})==1
            targets=[2,l-2] if c is None else [c%l]
            assert cand==sum(1<<u for u in targets) and inf==(c is None)
            for u in targets:
                assert u not in vals.values()
                assert len({leg[((u-t)*(1 if c is None else c-t))%l] for t in vals.values()})==1
    for l in aux:run(l)
    print(n,len(aux)*3,'screens')

if __name__=='__main__':
    assert __debug__
    root=Path(__file__).parent
    data={v[0]:v for v in (list(map(int,line.split()[:4])) for line in
                            (root/'inertia-orbits.txt').read_text().splitlines())}
    for n,p,d,r in [(689,13,6,53),(745,5,2,149),(831,277,3,277),(901,53,2,17)]:
        field(*data[n],p,d,r)
    for n,F in [(703,[(19,9),(37,3)]),(915,[(61,3)]),(921,[(307,9)]),(949,[(13,3),(73,3)])]:
        odd(*data[n],F)
    for name,key in [('primes',' aux '),('cubic',' split primes ')]:
        for line in (root/('inertia-'+name+'.txt')).read_text().splitlines():
            if key in line:check(*data[int(line.split()[0])],literal_eval(line.split(key)[1]))
    check(*data[915],[1831,7321])
    assert list(map(int,traces(42)))==[1,1,-6,-6,8,8,1]
