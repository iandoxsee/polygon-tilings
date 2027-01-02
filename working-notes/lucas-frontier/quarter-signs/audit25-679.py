"""Odd-part tests for 679. Run with Python 3.10+ and assertions enabled."""
from itertools import product
from pathlib import Path
from runpy import run_path
from sympy import primitive_root, primerange

helpers=run_path(str(Path(__file__).with_name('inertia-cubic.py')))
cubic=helpers['cubic']
N=679
X=[(1,-1,0),(1,0,1),(3,-1,-2)]
Y=[(1,-1,0),(3,-2,-1)]
aux=[6791,14939,19013]
def dot(a,b):return sum(u*v for u,v in zip(a,b,strict=True))
def shift(a):return a[-1:]+a[:-1]

def mixed(b,vectors):
    pp=[7,97]
    logs=[{pow(g,i,p):i for i in range(p-1)} for p,g in zip(pp,[3,5])]
    def tag(i):return (b*logs[0][i%7]+logs[1][i%97])%3
    assert tag(326)==(0 if b==1 else 1)
    I=[[i for i in range(N) if i%7 and i%97 and tag(i)==j] for j in range(3)]
    # Exact multiplication of period vectors by reducing the two prime tensor factors.
    def pair(A,B):
        out=[0]*N
        for x,y in product(A,B):
            seq=[((x+y)%N,1)]
            for p in pp:
                if (x+y)%p==0:
                    seq=[((i+j*(N//p))%N,-c) for i,c in seq for j in range(1,p)]
            for i,c in seq:out[i]+=c
        assert all(len({out[i] for i in C})==1 for C in I)
        return [out[C[0]] for C in I]
    table=[[pair(A,B) for B in I] for A in I]
    def mul(x,y):
        return tuple(sum(x[i]*y[j]*table[i][j][k] for i,j in product(range(3),repeat=2))
                     for k in range(3))
    one=(1,1,1)
    def norm(x):
        v=mul(x,mul(shift(x),shift(shift(x))))
        assert len(set(v))==1
        return v[0]
    def positive(x):
        # Three nonzero real conjugates. All positive iff all elementary sums positive.
        return norm(x)>0 and sum(x)>0 and sum(mul(x,shift(x)))>0
    assert [abs(norm(v)) for v in vectors]==([6790,50,76048] if b==1 else [6111,14259])
    # Determine the split primes needed after inverting ramified primes by strict descent.
    split=[p for p in primerange(151) if p not in pp and not tag(p)]
    base=[2,5] if b==1 else [3]
    todo=set(split)-set(base)
    for r in range(1,9):
        for i,j in product(range(-r,r+1),repeat=2):
            a=abs(norm((r,i,j)))
            assert a
            for p in pp:
                while a%p==0:a//=p
            for p in split:
                if a==p:todo.discard(p)
                while a%p==0:a//=p
        if not todo:break
    assert not todo
    # Splitting embeddings modulo p^9. Periods give an integral basis by odd conductor CRT.
    def places(p):
        S=[(0,0,0)]
        for i in range(9):
            A=[]
            for x,add in product(S,product(range(p),repeat=3)):
                w=tuple(a+p**i*c for a,c in zip(x,add))
                if (sum(w)-1)%p**(i+1):continue
                if all((w[j]*w[k]-dot(w,table[j][k]))%p**(i+1)==0
                       for j,k in product(range(3),repeat=2)):A.append(w)
            assert len(A)==3
            S=A
        return S
    columns=[]
    for v in vectors:
        for _ in range(2):
            u=shift(v)
            # Two independent candidates in the orbit of v/sigma(v).
            columns.append((v,u))
            v=u
    def local(x,p):
        assert x
        j=0
        while not x%p:j+=1;x//=p
        assert j+2<=9
        return (j%2, int(p==2 and x%4==3))
    loc=[]
    for p in base:
        for place in places(p):
            loc.append([tuple(x^y for x,y in zip(local(dot(v,place),p),local(dot(u,place),p)))
                        for v,u in columns])
    survivors=[]
    for bits in product(range(2),repeat=len(columns)):
        if any(dot(bits,row)%2 for matrix in loc for row in zip(*matrix)):continue
        V=one
        for bit,(v,u) in zip(bits,columns):
            if bit:V=mul(V,mul(v,u))
        if positive(V):survivors.append(bits)
    if b==1:
        # Independence by the 3 auxiliary split residue matrices.
        cubic(N,b,aux,vectors)
        assert len(survivors)==4
    else:
        # No relation passes even sign and valuation tests, proving independence.
        assert len(survivors)==1
    print('679',b,'split',split,'inverted',base,'unramified ordinary dimension',len(survivors).bit_length()-1)

def run():
    assert __debug__
    assert all(int(primitive_root(p))==a for p,a in [(7,3),(97,5)])
    assert pow(326,3,N)==1 and pow(2,16,N)==pow(326,2,N)
    assert all(pow(326,(p-1)//3,p)!=1 for p in (7,97))
    assert pow(7,32,97)!=1 and pow(97,2,7)==1
    for p in (7,97):helpers['signatures'](p,3,[1])
    traces=[t for t in range(97) if (t**3+t**2-2*t-1)%97==0]
    bits=[int(pow(1+t,48,97)==96) for t in traces]
    assert bits==[1,0,1]
    print('679 at 97 multiplier 3 bits',bits)
    mixed(1,X)
    mixed(2,Y)
if __name__=='__main__':run()
