"""Check mixed crossing, signed correction and completed square in even-collision.md."""
from sympy import primerange
from random import Random

def mag(x,t):
    return min(x%t,-x%t)

def run():
    rng=Random(5689)
    rows=corrections=squares=0
    for t in primerange(7,250):
        if t%4!=1: continue
        u=next(i for i in range(1,t) if i*i%t==t-1)
        h=(t-1)//2
        for _ in range(25):
            m=t*u
            K=rng.randrange(0,m//2)
            I=min(K%t,t-1-K%t)
            J=K//u
            for z in range(2,h+1):
                c=(u*z)%t
                def count(c):
                    w=pow(c,-1,t)
                    return sum((x%t and x%u!=0) and u*(x*w%t)<=x
                               for x in range(1,K+1))
                # u may be composite here. Only multiples of u are deleted.
                expected=sum((mag(c*y,t)<=I)+(mag(z*y,t)<=J)+
                             (mag(c*y,t)<mag(u*y,t))+(mag(z*y,t)<y)
                             for y in range(1,J+1))
                assert (count(c)+count(-c)-expected)%2==0
                rows+=1
        for i in range(1,h):
            if mag(u*i,t)!=i+1:continue
            for J in [i-1,i+1]:
                for z in range(2,h+1):
                    b=sum(mag(z*y,t)<y for y in [i,i+1])
                    right=sum(mag(z*y,t)<=J for y in [i,i+1])+(z==mag(u,t))
                    assert (b-right)%2==0
                    corrections+=1
                for d in [3,6]:
                    s=t//d
                    E=set(range(min(J,s)+1,max(J,s)+1))
                    C={i}
                    V=E^C
                    S=set(range(1,s+1))
                    Y=V^{mag(u*y,t) for y in V}
                    def corr(a,b,z):
                        return sum(mag(z*y,t) in a for y in b)
                    for z in range(2,h+1):
                        raw=corr(Y,E,u*z)+sum(corr(S,E,v) for v in [z,u*z])
                        raw+=sum(mag(z*y,t)<y for y in [i,i+1])
                        done=sum(corr(V^S,V,v) for v in [z,u*z])
                        assert (raw-done)%2==0
                        squares+=1
    print("Signed crossings, pair corrections, completed squares:",rows,corrections,squares)
if __name__=="__main__":
    run()
