"""Arithmetic checks for the twelfth-power variant in one-constant.md."""
from fractions import Fraction as F
from math import prod, isqrt
if not __debug__: raise SystemExit('Keep assertions enabled')
primes=[i for i in range(2,5000) if all(i%j for j in range(2,isqrt(i)+1))]
# Strict e^a > x via partial sums.
def below(x,a):
    term=total=F(1)
    for j in range(1,201):
        term=term*a/j
        total+=term
    assert x<total
below(2,F(7,10))
for start,stop,t,r,l,c in [(5005,20000,5,36,12,8),(20000,4000000,6,36,17,640),
                           (4000000,10**7,7,32,18,640),(10**7,10**18,14,27,43,640)]:
    assert prod(primes[1:t+2])>=stop
    assert prod(F(p-1,p) for p in primes[1:t+1])>=F(r,100)
    below(4*stop,l)
    lower=(start*(F(r,100)-F(1,12))-6)/3
    upper=F(23*c,12)+4+1+2**(t-1)*l
    assert lower>upper
    print(start,stop,'lower',lower,'upper',upper)
# The reciprocal-sum cutoff forces at least five distinct odd primes.
assert sum(F(1,p) for p in primes[1:5])<F(4,5)
assert prod(primes[1:6])>5005
for p,t in [(5,11),(7,25),(11,48)]:
    i=primes.index(p)
    assert sum(F(1,q) for q in primes[i:i+t])<F(4,5)
    if p==5:continue
    k=prod(primes[i+1:i+1+t])
    m=prod(primes[:i+1])
    d=prod(q-1 for q in primes[:i+1])
    assert k>=10**42 and m<=2310 and d<=480
for k,m,d in [(10**18//30,30,8),(10**42,2310,480)]:
    below(m,4 if m==30 else 8)
    below(8*k*m,120)
    assert k>27*(1227*d**12*(5 if m==30 else 9)+120)
    print('large n, m <=',m,'passed')
assert prod(p-1 for p in primes[:6])==5760<13**4
assert 27*1227*2<13**22
assert 54*14<13**70
print('large n, final prime >= 13 passed')
