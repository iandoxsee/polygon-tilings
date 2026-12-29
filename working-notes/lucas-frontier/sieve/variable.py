"""Shared-height audit, Python 3.10+, standard library only."""
from random import Random
from math import gcd
from itertools import product

def frac(L,e,d,t,x,j,U,a,b):
    """Finite transition using residue data only. Includes a=b=1."""
    R=2*L
    q=(d*t+e)%R
    K=((b-a*t)*pow(q,-1,2*b))%(2*b)
    I=a*U//L
    w=a*x//L
    base=sum((K*z+I)//b for z in range(1,j+1))
    v=e*w-(e<0)
    H=sum((i*d-a*y+v)//(a*b)+(y>0)
          for i in range(1,I%(2*a*b)+1)
          for y in range(b) if (K*y+i)%b==0)
    H+=a*b*(I//(2*a*b))
    D=0
    for r in range(1,w%(2*a*b)+1):
        # Number of z in [e<0, ceil(tr/b)) with bd z == q r (mod a)
        g=gcd(d,a)
        if r%g:continue
        step=a//g
        z=(q*(r//g)*pow(b*d//g,-1,step))%step
        low=int(e<0)
        high=(t*r+b-1)//b
        D+=(high-1-z)//step-(low-1-z)//step
    return (base+H+D)%2

def floors(q,c,j):
    c%=q
    if not c%2:c+=q
    ans,m,n,a,b=0,q,j+1,c,0
    while True:
        ans+=n*(n-1)//2*(a//m)+n*(b//m)
        a,b=a%m,b%m
        if a*n+b<m:return ans%2
        n,b=divmod(a*n+b,m)
        m,a=a,m

def verify(L,d,t,e,kn,kd,a,b):
    q=d*t+e
    R=2*L
    # X = kn/kd
    J=d*q*kn//kd
    U=L*(q-e)*kn//kd
    x=L*d*kn//kd
    got=frac(L,e,d%R,t%R,x%(L*R),J%R,U%(L*R),a,b)
    expect=floors(q,t*a*pow(b,-1,q),J)
    assert got==expect,(L,d,t,e,kn,kd,a,b,got,expect)
    assert (J-x//L)%2 == (J-J//q)%2
    return got

def run():
    rnd=Random(7169)
    checks=0
    for L in [4,6,12,60,120]:
        tests=[(a,b) for a in range(1,L+1) for b in range(1,L+1)
              if L%a==L%b==0 and gcd(a,b)==1]
        for _ in range(3000):
            e=rnd.choice([-1,1])
            d=rnd.choice([1,3,5,7,2*rnd.randrange(10**50)+1])
            t=rnd.choice([2,6,10,2*L,4*rnd.randrange(10**50)+2])
            q=d*t+e
            if q<=1 or gcd(q,L)>1:continue
            kn,kd=rnd.choice([(rnd.randrange(d),d),
                              (rnd.randrange(t*d),t*d),
                              (rnd.randrange(q*d),q*d),
                              (rnd.randrange(10**40),10**40)])
            a,b=rnd.choice(tests)
            verify(L,d,t,e,kn,kd,a,b)
            checks+=1
    print('single fractions including exact boundaries',checks)
    count=0
    for primes in [(3,5),(7,11),(5,13,17),(3,5,7,11,13)]:
        ds=[1]
        for p in primes:ds += [d*p for d in ds]
        h=ds[-1]
        for c,e in product([2,6,10],[-1,1]):
            q=c*h+e
            if gcd(q,60)>1:continue
            for k in [0,h-1,h,h+1,q-1,q,q+1,(h*q)//2,rnd.randrange(h*q//2)]:
                for a,b in [(1,1),(2,3),(15,4),(12,5),(5,12),(60,1)]:
                    for d in ds:verify(60,d,c*(h//d),e,k,h*q,a,b)
                    count+=1
    print('joint tests, all divisors',count)
if __name__=='__main__':run()
