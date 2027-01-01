"""Incremental signed count against a526915, using its rules for even P, odd Q.
Run alongside check_transfer.py with Python 3.10+.
"""
from math import isqrt, gcd
from collections import Counter
from check_transfer import classify, odd_sf, terms, witness
B=1000
def square(n):
    return n>=0 and isqrt(n)**2==n

def rule(p,q):
    if gcd(p,q)>1 or p*p<=4*q: return None
    if p%2: return 'A'
    if p%4==0 and square(q): return 'L'
    if p%4==2 and square(-q) and square(((p//2)**2-q)//2): return 'N'
    return 'X'

def new(p,q):
    if rule(p,q)!='X':return
    if q>0 and q%3==0 and square(q//3):return 'positive D3'
    if q<0 and p%4==2 and q%4==1 and odd_sf(-q*((p//2)**2-q))==3:return 'negative D3'
    if p%4==2 and square(q):
        v=isqrt(q)
        if classify(p,v) in ('large','critical','middle') and odd_sf(v*(p+2*v)) in (1,3):
            return 'split '+classify(p,v)+' D'+str(odd_sf(v*(p+2*v)))

def samples():
    prior=set()
    extra=set()
    for q in range(-31,32,2):
        for p in range(1,B+1):
            row=rule(p,q)
            if not row or (row=='X' and not new(p,q)):continue
            u,v,w=2,p,q
            while v<=B and abs(w)<=B:
                u,v,w=v,p*v-q*u,w*q
                if v<=B and abs(w)<=B and rule(v,w)=='X':
                    (prior if row!='X' else extra).add((v,w))
    return prior,extra

prior,extra=samples()
direct={}
for p in range(2,B+1,2):
    for q in range(-999,1000,2):
        tag=new(p,q)
        if tag:direct[p,q]=tag
print('Direct signed', {k:2*v for k,v in Counter(direct.values()).items()})
print('Overlap with prior sampling',2*len(prior&direct.keys()))
gains=direct.keys()-prior
print('Direct new signed',{k:2*v for k,v in Counter(direct[t] for t in gains).items()})
print('Additional new samples',2*len(extra-prior-direct.keys()))
bad=[]
for p,q in sorted(direct):
    seq=terms(p,q,24)
    for n in (16,20,24):
        if not witness(p,q,seq,n):bad.append((p,q,n))
print('Direct residual misses',len(bad),bad[:10])
print('Additional samples at positive P',sorted(extra-prior-direct.keys()))
assert not bad
total=1499778+2*len(gains | (extra-prior))
print('Projected draft count including new samples',total,'of 2433528',100*total/2433528)
