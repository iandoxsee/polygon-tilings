"""Finite checks for signature-periods.md. Standard library only."""
from math import isqrt

def prime(x):
    return x>1 and all(x%i for i in range(2,isqrt(x)+1))

def eliminate(rows):
    basis={}
    for x in rows:
        while x and x.bit_length() in basis:
            x^=basis[x.bit_length()]
        if x:
            basis[x.bit_length()]=x
    return len(basis)

def check(q,B,K):
    L=(q-1)//B
    assert prime(q) and B>=3 and sum(K)<=L
    rows=[]
    tested=0
    for k in K:
        assert prime(k) and B*B<k<q
        for b in range(1,B+1,2):
            a=b*pow(k,-1,2*q)%(2*q)
            c=(a*k-b)//(2*q)
            row=[(a*j//q)%2 for j in range(1,L+1)]
            assert row==[(2*c*j//k)%2 for j in range(1,L+1)]
            if q==167:print(k,b,a,c,''.join(map(str,row[:k])))
            rows.append(sum(x<<j for j,x in enumerate(row)))
            for s in K:
                if s!=k:
                    row=[x^y for x,y in zip(row,row[s:])]
            assert len(row)>=k and any(row[:k])
            tested+=1
    assert eliminate(rows+[(1<<L)-1])==tested+1
    return tested

if __name__=='__main__':
    assert __debug__
    count=check(167,3,[11,13])
    for B in [3,5,7,9,11]:
        K=[k for k in range(B*B,2*B*B) if prime(k)]
        q=next(q for q in range(B*sum(K)+1,B*sum(K)+800) if q%24==23 and prime(q))
        count+=check(q,B,K)
    print('Independent rows verified',count)
