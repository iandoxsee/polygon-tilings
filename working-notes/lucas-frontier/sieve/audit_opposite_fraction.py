"""Check the original prefix, without using the predicted odd list to count hits."""
from math import gcd
from bisect import bisect_right

def audit():
    cases = discrepancies = extended = 0
    for M,q in [(5,11),(7,13),(13,53),(15,29),(21,43),(35,71),(105,211)]:
        m=M*q
        units=[i for i in range(1,(m+1)//2) if gcd(i,m)==1]
        odds=[i for i in units if i%2]
        for s in range(3,min(M,33),2):
            if s%M in (1,M-1) or gcd(s,m)>1:
                continue
            for b in range(M//s+1,M//s+5):
                a=b*s-M
                if gcd(a*b,m)>1:
                    continue
                t=a*pow(b,-1,m)%m
                assert t%M==s%M and a%2!=b%2
                bound=min((2*m-1)//(s+1),(m-1)//(a+b))
                def overlap_keys(u):
                    return sorted(max(i,min(i*u%m,-i*u%m)) for i in units)
                left,right=overlap_keys(s),overlap_keys(t)
                for X in range(1,bound+1,2):
                    K=(m-X-2)//2
                    hits=bisect_right(odds,X//s)
                    assert bisect_right(left,K)%2==hits%2
                    assert bisect_right(right,K)%2==0
                    if (m,X,s,b)==(689,29,5,3):
                        assert hits==3 and a==2 and K==329
                    extended+=(s+1)*X>=m
                    cases+=1
                    discrepancies+=hits%2
    assert discrepancies>0 and extended>0
    print('Extended range beyond the first modulus:',extended)
    print("Formal comparisons and parity contradictions:",cases,discrepancies)

if __name__=="__main__":
    audit()
