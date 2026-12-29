"""Exhaust all intervals x by sweeping their endpoints, then rank translates."""
from math import gcd,isqrt
def rank(F,q):
    d=(q-1)//2
    piv={}
    for b in range(1,d+1):
        row=0
        for i in F:
            j=(i*b)%q
            row|=1<<min(j,q-j)
        while row:
            j=row.bit_length()
            if j not in piv:
                piv[j]=row
                break
            row^=piv[j]
    return len(piv)
def sweep(q,k,l):
    d=(q-1)//2
    R={}
    F=set(range(1,d+1))
    for i in range(1,d+1):
        for j in range(k):
            if gcd(j,k)>1: continue
            x=(k*i-q*j)%(k*q)
            x=min(x,k*q-x)
            assert x not in R
            R[x]=i
            if x*l<k*q:
                F.symmetric_difference_update([i])
    ranks=[]
    for x in sorted(R):
        F.symmetric_difference_update([R[x]])
        if len(F)%2==0:
            ranks.append(rank(F,q))
    assert min(ranks)>=isqrt(q//k)
    return len(ranks),min(ranks)
total=0
for q,k in [(127,5),(131,5),(139,5),(151,5),(347,7),(347,10)]:
    for l in [3,6]:
        count,mn=sweep(q,k,l)
        total+=count
        print(q,k,l,count,mn)
print('sampled even weights', total)
