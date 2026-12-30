"""Independent finite checks of divisors.md, with no external packages."""
from math import gcd

def direct(p,q,b,K,a):
    j=(-pow(a,-1,p))%p
    if (j*q+b)%2==0: j+=p
    return sum((j*q+b)*x//(p*q)-j*x//p
               for x in range(1,K+1) if gcd(p*q,x)==1)%2

def cleaned(p,q,b,K,a,sigma):
    J,t=K//q,K%p
    T=J if sigma==1 else p-1-J
    return sum(min(t,T)<z*a%p<=max(t,T) for z in range(1,b*K//q+1))%2

def check(p,q):
    sigma=1 if q%p==1 else -1
    d=(q-sigma)//p
    assert p*d==q-sigma
    n=0
    for b in range(1,d+1):
        if d%b: continue
        for K in range(p*q//2+1):
            vals=[direct(p,q,b,K,a)^cleaned(p,q,b,K,a,sigma)
                  for a in range(1,p) if (a*b-q)%p]
            assert len(set(vals))==1,(p,q,K,b,vals)
            n+=len(vals)
    return n

def triangular(p,q,t,J,a):
    return sum((a*z%p<=t)+(a*z%p<=q*z%p)+
               sum(q*i%p==a*z%p for i in range(z+1,J+1))
               for z in range(1,J+1))%2

def exception():
    p=29
    h=p//2
    # An odd primitive root modulo 29 is 31.
    assert len({pow(31,j,p) for j in range(p-1)})==p-1
    cols=[0]+[sum((31*(a*z%p)//p%2)<<a for a in range(1,h+1))
               for z in range(1,p)]
    cases=[]
    for q in range(1,p):
        for J in range(h+1):
            word={min(q*j%p,-q*j%p) for j in range(1,J+1)}
            for t in range(p):
                Y=word^set(range(1,min(t,p-1-t)+1))
                if not Y: continue
                col=0
                for i in Y: col^=cols[i]
                if col: continue
                vals=[triangular(p,q,t,J,a) for a in range(1,p) if a!=q]
                assert set(vals)=={0,1}
                cases.append((q,J,t))
    assert cases==[(q,4,t) for q in (12,17) for t in (4,24)]
    return cases

def grid():
    n=0
    for p in (7,11,17,29,53,101,149,211):
        for d in range(1,p//2+1):
            if 6*d**4>=p:break
            for A in range(1,p-2):
                for B in range(A+1,p-1):
                    assert len({sum(A<i*a%p<=B for i in range(1,d+1))%2
                                for a in range(1,p)})==2
                    n+=1
    return n

if __name__=="__main__":
    print("Direct slope comparisons",sum(check(p,q) for p,q in
          [(5,11),(5,19),(5,101),(7,13),(7,29),(11,23),(11,43)]))
    print("Interior interval checks",grid())
    print("Eliminated cases",exception())
