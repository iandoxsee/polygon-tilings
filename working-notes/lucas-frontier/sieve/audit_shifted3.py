"""Independent mask tests by direct folded residues. Python 3.10+."""
from math import gcd,isqrt
if not __debug__:raise SystemExit('Run without -O')
count=rows=0
for q in range(7,500,2):
    if any(q%i==0 for i in range(3,isqrt(q)+1,2)):continue
    N=3*q
    J=[j for j in range(1,N//2+1) if gcd(j,N)==1]
    rhs=sum((pow(2 if a%3==0 else -1,(q-1)//2,q)==q-1)<<a for a in range(1,N//2+1))
    masks=[0]
    for j in J:
        masks.append(masks[-1]^sum((min(j*a%N,-j*a%N)%2)<<a for a in range(1,N//2+1)))
    assert not masks[-1]
    count+=1
    for u in (1,2):
        c=sum(j*u<=q for j in J)
        for i,x in enumerate([0]+J):
            if i==c:continue
            if (5*x<=7*q if u==1 else 4*x<=3*q or (x<=q and (q%48!=47 or ((q+1)&-(q+1)).bit_length()%2==0))):
                rows+=1
                assert (masks[i]^masks[c]) not in (0,rhs)
print(count,'primes,',rows,'cutoffs checked')
