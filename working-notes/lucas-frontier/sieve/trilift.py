"""Refine every first-stage match to 63 tests by direct Euclidean sums."""
from functools import lru_cache
from math import gcd
from subprocess import check_output
from sympy import jacobi_symbol
from audit_transport import floors

L,R,m=120,240,3
tests=[(-1,1)] + [(a,b) for a in range(1,L+1) for b in range(1,L+1)
                    if L%a==L%b==0 and gcd(a,b)==1 and a+b>2]

def vector(v,c,k):
    bias = floors(v,c,k)^floors(v,c*3,k//3)
    return sum((bias^floors(v,c*r,k)^floors(v,3*c*r,k//3))<<i for i,r in enumerate(steps))

def lift(e,c,p,filename):
    q=3*(7200+c)*(7200+p)+e
    data={}
    for raw in check_output([filename,str(e),str(c),str(p)],text=True).splitlines():
        a,b=map(int,raw.split())
        u=(a%360,60*a//q)
        data.setdefault(u,set()).add((b%360,60*b//q,60*(7200+c)*b//q%7200))
    print(e,c,p,len(data),sum(map(len,data.values())))
    for C in (28800+c,28920+c):
      for P in (28800+p,28920+p):
        v=3*C*P+e
        global steps
        steps=[a*pow(b,-1,v)%v for a,b in tests]
        tgt=sum((int(2*pow(r,-1,v)>v)^int(int(jacobi_symbol(r,v))<0))<<i for i,r in enumerate(steps))
        @lru_cache(None)
        def right(k,z,w):
            words=set()
            for h in (2*z,2*z+1):
                for i in range(0,28800,14400):
                    for j in (2*w+i,2*w+i+1):
                        U=h*C+(j-h*C)%28800
                        low=(v*U+L*C-1)//(L*C)
                        for t in range(0,720,360):
                            b=low+(k+t-low)%720
                            assert L*b//v==h and L*C*b//v==U
                            words.add(vector(v,C,b))
            return words
        count=0
        for (k,z),rows in data.items():
            left=set()
            for h in (2*z,2*z+1):
                low=(h*v+L-1)//L
                for t in range(0,720,360):
                    a=low+(k+t-low)%720
                    assert L*a//v==h
                    left.add(tgt^vector(v,pow(3,-1,v),a))
            for row in rows:
                if left&right(*row):
                    count+=1
        print('lift',C,P,'bad',count,flush=True)
        assert count==0
if __name__=='__main__':
    from sys import argv
    for line in open(argv[1]):
        if line.startswith("bad "):
            e,c,p=map(int,line.split()[1:])
            lift(e,c,p,argv[2])
