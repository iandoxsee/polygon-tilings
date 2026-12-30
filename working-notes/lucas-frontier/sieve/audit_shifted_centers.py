"""Check the two lists and cyclic crossings, independent of any Lucas assumptions."""
from math import gcd
from bisect import bisect_right, bisect_left

def run():
    masks = tests = multi = 0
    for M,q in [(5,241),(7,113),(11,89),(13,313),(15,241),(21,337),(35,281)]:
        assert q%M in (1,M-1)
        m=M*q
        for d in (3,4,6):
            g=gcd(d,m)
            h=d//g
            for a in [-1,1]:
                for L in list(range(4,4*q,4)):
                    K=m//d+a*L
                    if K<=0 or 2*K>=m or abs(d*K-m)*12>m:
                        continue
                    masks+=1
                    js=[j for j in range(min(K,m//d)+1,max(K,m//d)+1)
                        if gcd(j,m)==1]
                    D=abs(h*K-m//g)-(a==-1)
                    residues={a*(h*v-m//g)%d for v in range(d) if gcd(v,g)==1}
                    ys=[b for b in range(1,D+1) if b%d in residues and gcd(b,m//g)==1]
                    assert sorted(abs(h*j-m//g) for j in js)==ys
                    X=h*K+m//g if a==1 else h*(m-K)-m//g
                    N=X/D
                    H=(1+int(N/(M*d)))*M*d
                    for s in range(1,int(1.3*N)+1):
                        if not 11*X<10*s*D<13*X or (s+1)%d or gcd(s,m)!=1:
                            continue
                        for t in (s,s+H):
                            if gcd(t,m)!=1:
                                continue
                            tests+=1
                            hits=sum(min(t*j%m,m-t*j%m)<=K for j in js)
                            levels=0
                            calc=0
                            for k in range(1+t*D//(h*m)+2):
                                lower=(m//g if a==1 else h*m-m//g)+k*h*m-h*K
                                upper=(m//g if a==1 else h*m-m//g)+k*h*m+h*K
                                if lower>t*D:
                                    break
                                levels+=1
                                calc+=bisect_right(ys,upper//t)-bisect_left(ys,(lower+t-1)//t)
                            multi+=levels>2
                            assert calc==hits
                            if s==t:
                                assert hits==(bisect_right(ys,X//s) if a==1
                                              else len(ys)-bisect_left(ys,(X+s-1)//s))
    print('Lists, multipliers, with three or more windows:',masks,tests,multi)
    assert min(masks, tests, multi)>0

if __name__=='__main__':
    run()


def rational():
    # Test local stability only. M and q need not be Lucas parameters.
    from random import Random
    rng=Random(5533)
    rows=positions=ties=0
    for d in [3,4,6]:
        for common in [1,3] if d!=4 else [1]:
            for b in range(2,90):
                if b%d!=(0 if common==1 else 1):continue
                s=100000*d-1
                for a in range(11*d,19*d):
                    M=s*b-a
                    if M%2!=1 or gcd(d,M)!=common or gcd(b*s*(s+d),M)!=1:
                        continue
                    q=2*M+1
                    if gcd(b*s*(s+d)*a*(a+b*d),q)!=1:continue
                    m=M*q
                    for sig in [-1,1]:
                        K=m//d+sig*(m//s//2)
                        rows+=1
                        for _ in range(60):
                            j=m//d+sig*rng.randrange(1,m//s//2)
                            if gcd(j,m)!=1:continue
                            t0=pow(b,-1,m)*a%m
                            t1=(t0+d)%m
                            def hit(t):
                                return min(t*j%m,-t*j%m)<=K
                            positions+=1
                            assert hit(t0)==hit(t1)
                            k=-a*j*pow(m,-1,b)%b
                            if (a+d*k+b)%(d*b)==0:
                                ties+=1
                                assert common==3 and hit(t0)==(sig==1)
                    break
    print('Rational rows, positions, negative ties:',rows,positions,ties)
    assert rows and positions and ties


if __name__=='__main__':
    rational()
