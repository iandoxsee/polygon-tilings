"""Every proper prefix, including E=1. Only folded distances are used."""
from math import isqrt
if not __debug__:
    raise SystemExit('Run without -O')
cases = total = 0
for q in range(5,3000,2):
    if any(q%d==0 for d in range(3,isqrt(q)+1,2)):
        continue
    n=3*q
    J=[i for i in range(1,n//2+1) if i%3 and i%q]
    assert len(J)==q-1
    tests=[q]+[b*pow(2,k,n)%n for k in range(-q.bit_length()-3,q.bit_length()+3)
               for b in [1,3]]
    live={(t,e) for t in range(1,q-1) for e in [0,1]}
    total+=len(live)
    for a in tests:
        bit=int(pow(-1 if a%3 else 2,(q-1)//2,q)!=1)
        v=0
        for j,x in enumerate(J,1):
            v ^= min(a*x%n,-a*x%n)%2
            if v:live.discard((j,0))
            if v!=bit:live.discard((j,1))
        assert v==0
        if not live:break
    assert not live,(q,live)
    cases+=1
print(cases,'primes',total,'prefix/bit pairs, zero survivors')
