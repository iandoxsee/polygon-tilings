from math import gcd
from sympy import totient,jacobi_symbol,divisors,factorint

def z(d,x):
    return (x+d//2)%d-d//2

def test(b,d,D):
    M=(1<<b)*d
    lifts={i:[] for i in range(1,d//2+1) if gcd(i,d)==1}
    L=M//4
    for j in range(1,2*L,2):
        if gcd(j,d)==1:
            i=abs(z(d,j*((d+1)//2)))
            lifts[i].append(j)
    chi=lambda v:int(jacobi_symbol(v,D)==-1)
    a=0
    for x in range(1,min(2*M,28),2):
        for u in range(1,min(2*M,40),2):
            if gcd(u,d)>1:continue
            c,t,h=0,0,0
            for i,nodes in lifts.items():
                e=sum(j*x*u//M-j*x//M for j in nodes)%2
                t+=e
                c+=chi(2*i)*e
                h+=z(d,x*i)
                assert e==(z(d,x*i)+z(d,x*i*u))%2
            assert not t%2
            assert c%2==chi(u)*(h%2)
            if len(factorint(d))>=2:assert not c%2
            a+=1
    return a
def references():
    for m in [8,16,32,64]:
        assert sum(3*j//m for j in range(1,m//2,2))%2==1
if __name__=='__main__':
    t=0
    for d in [5,9,13,15,17,21,25,33,35,45,65,85,105,165,231,385]:
        Ds=[D for D in divisors(d) if D>1 and D%4==1 and max(factorint(D).values())==1]
        for b in range(2,7):
            for D in Ds:
                t+=test(b,d,D)
    print('Assertions passed for',t,'parameter choices')
    references()
    print('Pure 2 counterexamples verified')
