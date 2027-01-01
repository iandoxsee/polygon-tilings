"""Check small cyclotomic identities independently on the original recurrence."""
from math import gcd,isqrt
from check_transfer import terms, witness
count=0
for P in range(4,10001,2):
    if P%3==0:continue
    a=terms(P,3,12)
    v2=P*P-6
    v3=P**3-9*P
    v4=v2*v2-18
    C=[P*P-9,a[7],v4,v3*v3-27,P**4-15*P*P+45,a[11],v2*v2-27]
    parts=[None,None,P,P*P-3,v2,a[5]]+C
    for n in range(6,13):
        z=1
        for j in range(2,n+1):
            if n%j==0:z*=parts[j]
        assert z==a[n]
        assert witness(P,3,a,n),(P,n)
        if n==7:assert a[n]%8==5
        if n==11:
            assert a[n]%8==(5+P*P)%8
            r=8*P**5-108*P**3+279*P
            t=P-10
            assert r*r-64*a[n]==216*P**4+81*P**2+15552
            assert 64*a[n]-(r-2)**2==32*t**5+1384*t**4+22928*t**3+177359*t**2+605896*t+595504
            if P%4:assert t>=0 and r%8 in (2,6) and (r-2)**2<64*a[n]<r**2
        count+=1
assert terms(4,3,5)[5]==121
print(count,'small-index checks, including cyclotomic identities, passed')
