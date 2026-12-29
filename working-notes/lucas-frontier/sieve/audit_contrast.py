"""Construct the desired single zero on the two selected columns only."""
from pair_span import pairs
from math import gcd

def examples(p,s):
    m=p*s
    q=p//2
    D=p*(s//2)
    S,P=s*pow(s,-1,p),p*pow(p,-1,s)
    def crt(i,k):
        return (i*S+k*P)%m
    for d in range(1,s):
        k=2*d*pow(p,-1,s)%s
        l=k*pow(s//p+1,-1,s)%s
        j0=D*pow(l-k,-1,s)%s
        choices=[]
        for shift in [s*q,-s*q]:
            def indicator(y):return int(y%m>=m-D)
            zeros=[y for y in range(j0*k%s,m,s) if indicator(y)==indicator(y+shift)]
            assert len(zeros)==1
            choices.append((zeros[0]%p,shift))
        assert choices[0][0]!=choices[1][0]
        t,r=next(choice for choice in choices if choice[0])
        for h in range(1,p):
            j=crt(t*pow(h,-1,p),j0)
            a=(j+r)%m
            if 2*a>m:
                j=m-j
                a=m-1-a
            assert gcd(j,m)==1 and 0<=a<=m//2
            def E(u):return (((u-1)*j+a)//m+u*j//m)%2
            assert [i for i in range(1,p) if E(crt(i,k))==E(crt(i,l))]==[h]
    return (p-1)*(s-1)

def control():
    # p=3, s=7, a=0, c=2, X supported on 11.
    def E(d,u):return (((u-1)*11)//d+u*11//d+11//d)%2
    def H(d,x):return int(2*(x%d)>d)
    for r in (3,7):
        z=2*pow(21//r,-1,r)
        assert all(E(r,u)==H(r,z*pow(u,-1,r))^H(r,z) for u in range(1,r))
    assert [i for i in [1,2] if E(21,(7*i+15*6)%21)==E(21,(7*i+15*2)%21)]==[2]
    assert E(21,4)!=sum(H(d,2*pow(4,-1,d))^H(d,2) for d in (3,7,21))%2

if __name__=='__main__':
    control()
    print('Two-column constructions checked:',sum(examples(*ps) for ps in pairs(1200)))
