"""Outward rational bounds for two spectral profiles and the 840-row ledger."""
from fractions import Fraction as F
from math import prod, gcd
from functools import cache
import csv
from audit39 import ln

@cache
def hi(x):
    return ln(x)[1] if x>=1 else -ln(1/x)[0]
def lo(x):return -hi(1/F(x))
def R(a,b):return 1/a-1/b
def entropy(a,b):
    t=b/a
    return R(a,b)*((t*hi(t)-(t-1)*lo(t-1))/(t-1)-F('2.414'))

def constants():
    assert lo(55)>4
    assert F('.5772')+lo(F('6.28318'))>F('2.414')
    A,B,C,D,r=map(F,['.225','.53','1.24','1.55','1.4'])
    def integral(a,b,t,U):
        y=1/t
        assert a<y<b
        u,v=(hi,lo) if U else (lo,hi)
        return (t*u(y/a)+2*R(y,b)-t*v(b/y))/2
    def tent(t,upper=False):
        return integral(A,D,t,upper)+integral(B,C,t,upper)
    def U(up=False):return tent(F(1),up)-(lo(2) if up else hi(2))
    r1,r2=R(A,D),R(B,C)
    assert 1<r2 and r1+r2<5
    assert 0<U()<U(True)<F('.6')
    assert 0<tent(r)<tent(r,True)<F('1.45')
    margin=(U()/2+tent(r)/6-(r1+r2)/12)/r2
    assert margin>F('.119')
    # Integrating each derivative loss triangle at the poles and the zeros.
    assert (F(2)/(1-F(2,30)**2)+6*r/(1-F(6,30)**2))/r2<11
    # Euclidean height excess above H/12.
    assert F('1.35')**3>1+F('1.415') and F('1.415')**2>2
    assert hi(F('1.35')+1/F('1.35'))/2<F('.4')
    cp=(entropy(A,B)+4*entropy(B,C)+entropy(C,D))/4
    disc=(r1+3*r2)*hi(3)/8
    assert D/A<7
    contact=sum(hi(p)/(2*e)*max(0,R(max(a*l,c),min(b*l,d)))
                for p,l,e in [(2,4,1),(3,3,2)]
                for a,b in [(A,D),(B,C)] for c,d in [(A,D),(B,C)])
    fee=(cp+disc+contact+F('.4')*(r1+r2))/r2
    assert fee<F('1.4')
    assert fee+F('5.5')*hi(2)+2*hi(3)<8
    print("Mixed orders: margin >",int(margin*10**6),"/10^6; fixed spectral cost < 1.4")
    # Totally real coefficient field, one selected embedding.
    b=F('1.9');a=F(3,16)/b;q=a/b
    t=R(a,b);y=2-2/b
    assert t/y<F('10.15') and t/y/15<F('.6761')
    cross=sum(2*hi(p)/e*(F(1,l)-q)/(1-q)
              for p,e,l in [(2,1,16),(3,2,9),(5,4,5)])
    reflect=(2*hi(2)-2*(1+q)*lo(1+q)+2*q*hi(2*q))/(2*(1-q))
    cost=entropy(a,b)/t+reflect+cross+hi(1125)/4+hi(30)+F('2.5')*hi(2)
    assert cost<F('5.5')
    print("Single embedding: normalized cost <",int(cost*10**6)+1,"/10^6")

def factors(n):
    out=[];m=n;p=2
    while p*p<=m:
        if m%p==0:
            out.append(p)
            m//=p
            assert m%p
        p+=1
    if m>1:out.append(m)
    assert prod(out)==n
    return out

def tests(n):
    ps=factors(n)
    W=2**(len(ps)-1)
    ph=prod(p-1 for p in ps)
    dihedral=[];cyclic=[]
    for i in range(len(ps)):
        m=prod(ps[:i]);k=n//m
        if k<30:break
        rad=m//gcd(m,6)
        inherited=sum(k//p for p in ps[i:])
        d=F('1.5') if m==1 else F(1)
        gain=F('.119')*k-F(11,k)-d-F(inherited,2)
        fee=8+hi(rad)+F(len(ps)-i,2)*hi(2)
        dihedral.append((4*gain-fee,m,gain,fee))
        if 30%m:continue
        u=prod(p-1 for p in ps[:i])
        gain=F(ph,u)-F('.6761')*k-F('10.15')
        fee=F('10.15')*F('5.5')+(W*hi(ps[0])+hi(n))/u
        cyclic.append((4*gain-fee,m,gain,fee))
    return max(dihedral),max(cyclic)

def main():
    constants()
    rows=[]
    with open('residual40.csv') as f:
        for row in csv.DictReader(f):
            n=int(row['index'])
            if n<=1000:continue
            d,c=tests(n)
            if row["unsettled"]=="both" and c[0]>0 and n%2==0:assert factors(n)[1]<=7
            def tag(t):
                return str(t[1]) if t[0]>0 else 'open'
            rows.append([n,tag(d),'prior' if row['unsettled']=='complex' else tag(c)])
    assert len(rows)==len(set(row[0] for row in rows))==840
    with open('ledger41.csv','w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['n','nonreal_m','real_m'])
        w.writerows(rows)
    for j in [1,2]:
        missing=[n for n,*v in rows if v[j-1]=='open']
        print(['','Nonreal','Real'][j],len(missing),missing)
    left=[n for n,d,c in rows if 'open' in (d,c)]
    print("Union",len(left),left)
    print("Beyond twice the previous census", sorted(set(n//gcd(n,2) for n in left if n//gcd(n,2)>1000)))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Leave assertions on')
    main()
