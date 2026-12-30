"""An elementary replay of the odd-degree bridge for 277 and 349."""
from itertools import product
from fractions import Fraction
from math import isqrt

def prime(a):return a>1 and all(a%i for i in range(2,isqrt(a)+1))

def check(p,L,T,rows):
    assert prime(p) and prime(L) and (L-1)%p==0
    t=(p-1)//3
    H=[a for a in range(1,p) if pow(a,t,p)==1]
    assert len(H)==t
    coeff=[0]*p
    for i,v in enumerate(T):
        for x in product(H,repeat=i):coeff[sum(x)%p]+=v
    assert len(set(coeff))==1
    bound=2*p//9
    split=[l for l in range(2,bound+1) if prime(l) and pow(l,t,p)==1]
    assert list(rows)==split
    print('prime',p,'bound',bound,'split',split)
    # Polynomial arithmetic on x^3 = -T[2] x^2 - T[1] x - T[0].
    def mul(A,B):
        C=[0]*5
        for i,a in enumerate(A):
            for j,b in enumerate(B):C[i+j]+=a*b
        for i in [4,3]:
            for j in range(3):C[i-3+j]-=T[j]*C[i]
        return C[:3]
    for l,(a,b,c,d) in rows.items():
        u=[Fraction(j,d) for j in (c,b,a)]
        (x,y,z),(j,k,r),(f,g,h)=[mul(u,w) for w in [(1,),(0,1),(0,0,1)]]
        tr=x+k+h
        pair=x*k+x*h+k*h-j*y-z*f-g*r
        det=x*(k*h-g*r)-j*(y*h-z*g)+f*(y*r-z*k)
        assert tr.denominator==pair.denominator==det.denominator==1
        assert abs(det) in (l,l*L)
        print('  norm at',l,int(det))
    # Split-prime character test on the orbits of order (p-1)/12.
    fold=lambda x:min(x%p,-x%p)
    r=(p-1)//12
    tau={277:113,349:64}[p]
    unused=set(range(1,(p+1)//2))
    orbits=[]
    while unused:
        a=min(unused)
        o={fold(a*pow(tau,i,p)) for i in range(r)}
        assert len(o)==r and fold(pow(tau,r,p))==1 and o<=unused
        orbits.append(o)
        unused-=o
    w=next(x for x in range(2,L) if pow(x,p,L)==1)
    S={i*i%L for i in range(1,L)}
    eta=lambda i:(pow(w,i,L)+pow(w,-i,L))%L
    for c in (0,1,-1):
        groups=[[(eta(i),((1+c*eta(i))%L) in S) for i in o] for o in orbits]
        hits=[]
        for z in range(L+1):
            pats=[]
            for o in groups:
                cur=None
                for a,bit in o:
                    b=(z-a)%L if z<L else 1
                    if not b:continue
                    t0=(b in S)^bit
                    if cur is None:cur=t0
                    elif t0!=cur:break
                else:
                    pats.append(cur)
                    continue
                break
            else:
                assert len(set(pats))==1
                assert not any(z==x or (1+c*x)%L==0 for o in groups for x,_ in o)
                hits.append(z)
        assert hits==([2,L-2,L] if c==0 else [(-c)%L])
        print('  auxiliary',L,'twist',c,'hits',hits)

if not __debug__:raise SystemExit('Run without -O')
check(277,1109,(236,-92,1,1),{
 2:(-1,21,-62,4),13:(-2,-18,65,1),19:(-1,-5,47,1),37:(7,65,-256,2),
 41:(3,17,-179,1),59:(-13,-51,1020,2),61:(-14,-60,1163,1)})
check(349,3491,(-517,-116,1,1),{
 11:(-5,31,387,1),17:(2,-17,-93,1),31:(-3,14,294,1),37:(0,2,13,1),
 41:(6,-32,-545,1),47:(-10,57,739,1),53:(-8,36,725,1),
 61:(8,-45,-681,1),67:(-15,92,1127,1)})
