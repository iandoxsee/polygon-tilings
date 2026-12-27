"""Effective Diophantine reduction for the quintic sequence.

Run python3 effective.py from this directory. See effective.md for the proof.
Only exact integer arithmetic is used. Shared code from cubic/reduce.py.
"""
from cubic import reduce as c
from math import comb
from itertools import combinations
if not __debug__:raise RuntimeError('assertions required')

# Scaled complex integer operations, only to find a candidate center by Newton.
def center():
    D=c.D
    x,y=1589*D//10000,11509*D//10000
    g=[1,-1,0,1,-1,1]
    def poly(x,y,coeff):
        u=v=0
        for t in reversed(coeff):
            u,v=(u*x-v*y)//D+t*D,(u*y+v*x)//D
        return u,v
    for _ in range(12):
        a,b=poly(x,y,g)
        d,e=poly(x,y,[i*g[i] for i in range(1,6)])
        q=d*d+e*e
        x-=(a*d+b*e)*D//q
        y-=(b*d-a*e)*D//q
    # Certify a disk with center (x+iy)/D and radius 100/D
    # by applying Rouche directly to g((x+iy+t)/D)*D^5 on |t|=100.
    assert abs(10000*x-1589*D)+abs(10000*y-11509*D)+10000*100<D
    powers=[(1,0)]
    for _ in range(5):
        a,b=powers[-1]
        powers.append((a*x-b*y,a*y+b*x))
    co=[tuple(sum(g[j]*comb(j,i)*powers[j-i][k]*D**(5-j)
            for j in range(i,6)) for k in range(2)) for i in range(6)]
    assert max(map(abs,co[1]))*100>sum((abs(a)+abs(b))*100**i
            for i,(a,b) in enumerate(co) if i!=1)
    return ((x-100,x+100),(y-100,y+100))

def plus(z,w):
    return c.add(z[0],w[0]),c.add(z[1],w[1])
def times(z,k):
    return c.scale(z[0],k),c.scale(z[1],k)
def conj(z):
    return z[0],c.scale(z[1],-1)
def large(z,denom):
    return any(x*denom>c.D or y*denom< -c.D for x,y in z)
def evaluate(z,co):
    v=ZERO
    for t in reversed(co):
        v=plus(c.prod(v,z),times(ONE,t))
    return v

def run(bits,max_m,B,E,last):
    global ZERO,ONE
    c.setup(bits)
    ZERO=((0,0),(0,0))
    ONE=(c.ONE,(0,0))
    r=c.b=center()
    print('Quintic root certified, precision',bits,flush=True)
    # z=1/r from g(r)=0.
    z=evaluate(r,[1,0,-1,1,-1])
    L=evaluate(z,[0,1,-1,-1,1])
    R=evaluate(z,[0,1,0,-1])
    S=evaluate(z,[0,1,0,0,0,0,1])
    J=evaluate(z,[-1,1,0,-1])
    base=[ONE,R,S,J]
    trial=base+[plus(A,times(B,s)) for A,B in combinations(base[1:],2) for s in (-1,1)]
    assert large(L,2)
    for G in base[1:]:
        # |G| > 1.05 by interval component bounds or the squared modulus.
        assert c.add(c.mul(G[0],G[0]),c.mul(G[1],G[1]))[0]*400>441*c.D
    T=c.Test(max_m,B,E,15)
    negL=conj(L)
    for G in trial:
        assert large(G,20)
        T.check(c.phase(c.prod(G,negL)),0,'leading')
    for delta in range(E):
        t=c.power(r,delta) if delta else ONE
        for k,G in enumerate(base):
            if k==0 and delta==0:continue
            for sign in (-1,1):
                B0=plus(c.prod(t,G),times(ONE,sign))
                mu=c.phase(c.prod(B0,negL))
                if k==0:T.check(mu,delta,('pair',k,delta,sign))
                else:assert c.close(delta*T.tau-mu,c.D)>T.err
    T.report()
    if not last:return
    # C_r=r^3(r-1)/g'(r). For U=(u,v), det(U,C_r*(1,r))=(ur-v)C_r.
    # The argument is unchanged after multiplying by |g'(r)|^2.
    gp=evaluate(r,[-1,0,3,-4,5])
    LC=c.prod(c.prod(L,evaluate(r,[0,0,0,-1,1])),conj(gp))
    LCr=c.prod(LC,r)
    a=[1,0,-1,-1,1]
    while len(a)<=E:
        a.append(a[-1]-a[-2]+a[-4]-a[-5])
    def check(u,v):
        phase=c.phase(plus(times(LCr,u),times(LC,-v)))
        T.check(c.D//2-phase,E,(u,v))
    for i in range(1,E):
        if i in (4,5):continue
        u,v=a[i:i+2]
        check(u,v)
        for j in range(1,i):
            if j in (4,5):continue
            for sign in (-1,1):
                check(u+sign*a[j],v+sign*a[j+1])
    T.report()

if __name__=='__main__':
    run(1100,10**120,135,2600,False)
    run(500,10**42,55,1200,True)
