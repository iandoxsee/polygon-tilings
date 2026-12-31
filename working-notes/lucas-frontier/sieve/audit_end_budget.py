from math import gcd
from sympy import primerange, divisors
def W(y,h):
    return min(y%h,(-y)%h)%2
def audit(m,L):
    N=L*m
    dd=[L*d for d in divisors(m)]
    def D(a):
        return sum(W(pow(a,-1,h),h) for h in dd if gcd(a,h)==1)%2
    def C(a):
        return sum(gcd(j,m)==1 for j in range(1,a+1))%2
    assert D(1)==D(2)==0
    xs=0
    for t in range(1,min(m//4,40)):
        for s,e,w in [(L*t-1,1,1),(2*L*t-1,2,2),((2*t+1)*L-1>>1,1,2)]:
            if gcd(s,N)>1:continue
            a=(e*pow(s,-1,N))%N
            assert D(a+w)==0 and (a+w)%N
            assert D(a)==(C(t-1) if e==2 else C(2*t)^C(t))
            if w==1:
                js=range(1,min(101,(N-1)//(2*(s+1))+1))
            else:
                js=[(N-y)//2 for y in range(1,min(101,(N-1)//(2*s+e)+1),2)]
            for j in js:
                assert W(a*j,N)^W((a+w)*j,N)==W(w*j,N)
                xs+=1
    return xs
if __name__=='__main__':
    print(sum(audit(p*q,L) for p in primerange(3,40) for q in primerange(p+2,130) for L in [p,q,p*q,p*p]))
