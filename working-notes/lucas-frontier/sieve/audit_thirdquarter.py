from pair_span import prime
from math import gcd
for s in [s for s in range(5,76,2) if prime(s)]+[137,139]:
 m=3*s
 a=(-3*pow(4,-1,m))%m
 assert a in [m//4,m-1-m//4]
 for j in range(1,m):
    if gcd(j,m)>1:continue
    def f(t):return t%s%2
    def M(t):return int(s<3*(t%s)<2*s)
    def G(t):return f((2*t*pow(3,-1,s)-1)*j+a)
    def B(d,u):return (((u-1)*j+a)//d+u*j//d+j//d+a//d)%2
    def E(k):return B(m,(3*pow(3,-1,s)*(k-1)+1)%m)
    for t in range(1,s):
        assert G(2-t)^G(2+t)^G(3*t)^G(t)==E(2*t)^E(-2*t)^B(s,2*t)^B(s,2*t*pow(3,-1,s))
        r=3*pow(2,-1,s)
        assert G(r+t)^G(r-t)^G(2*t)^G(4*t)==B(s,4*t*pow(3,-1,s))^B(s,8*t*pow(3,-1,s))
        v=pow(3*t,-1,s);z=2*pow(3,-1,s)
        assert M(v+z)^M(v-z)^M(v)==int(t!=1 and t!=s-1)
print('D,V and targets passed')
