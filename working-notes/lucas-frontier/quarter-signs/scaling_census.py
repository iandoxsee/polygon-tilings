"""Conditional scenario counts, using the draft census at a526915 and the
sampling and sign arguments. No tests of the proposed general lemmas."""
from math import gcd,isqrt
from check_transfer import classify,odd_sf,primes
from collections import Counter
B=1000
def square(n):return n>=0 and isqrt(n)**2==n
def row(p,q):
    if p%2:return 'prior',0
    if p%4==0 and square(q):return 'prior',0
    if p%4==2 and square(-q) and square(((p//2)**2-q)//2):return 'prior',0
    if q>0 and (p%4==0 or q%4==3):return 'positive',odd_sf(q)
    if q<0 and p%4==2 and q%4==1:return 'negative',odd_sf(-q*((p//2)**2-q))
    if p%4==2 and square(q):
        v=isqrt(q)
        if classify(p,v)!='untreated':return 'split',odd_sf(v*(p+2*v))
    return 'no',0
def stage(p,q):
    r,d=row(p,q)
    if r=='prior':return 0
    if r=='no':return 99
    if d in (1,3):return 1
    if d==5:return 2
    if d==15:return 3
    if len(primes(d))==1:return 4
    if len(primes(d))==2:return 5
    return 6
# Sample parents with odd Q only. Only targets with even P, odd Q can be
# newly counted by the rules being compared here. Signs of P have equal reach.
def counts():
    via={}
    for q in range(-31,32,2):
        for p in range(1,B+1):
            if gcd(p,q)>1 or p*p<=4*q:continue
            s=stage(p,q)
            u,v,w=2,p,q
            while v<=B and abs(w)<=B:
                u,v,w=v,p*v-q*u,w*q
                if v<=B and abs(w)<=B and v%2==0:
                    via[v,w]=min(s,via.get((v,w),99))
    hist=Counter()
    for p in range(2,B+1,2):
        for q in range(-999,1000,2):
            if p*p<=4*q or gcd(p,q)!=1:continue
            hist[min(stage(p,q),via.get((p,q),99))]+=2
    assert sum(hist.values())-hist[0]==787848
    assert hist[1]==5510
    total=1499778
    print('Stage | newly covered | cumulative | share')
    for i,name in enumerate(['repository draft census','earlier D=1,3 additions','add D=5','also D=15','also all singletons','also all pairs','all finite sets']):
        if i:total+=hist[i]
        print(name, hist[i] if i else '-',total,round(total*100/2433528,2),sep=' | ')
    print('Still outside the selected all-index transfers at even P, odd Q:',hist[99])
if __name__=='__main__':counts()
