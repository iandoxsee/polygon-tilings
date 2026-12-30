"""Check the exact inversion ledger without assuming constant directed parity."""
from sympy import primerange
trials=half=0
for p in primerange(11,130):
    for c in range(2,min(14,p-1)):
        b=c+1
        for A in range(1,p//(b+1)):
            for B in range((b+1)*A,p-c*A):
                def F(x):
                    return sum(A<i*x%p<=B for i in range(1,A+1))
                def pair(x):
                    return F(x)-F(x*pow(x-1,-1,p))
                x,y=pow(b,-1,p),-pow(c,-1,p)
                def U(t):
                    return sum(i*t%p<=B<i*t%p+i for i in range(1,A+1))
                assert F(x+1)-F(x)==A//b-A//(b+1)-U(x)
                assert F(y)-F(y+1)==U(y)
                assert F(y+1)-pair(y+1)==0
                assert F(x+1)-pair(x+1)==A-A//(b+1)
                assert U(y)-U(x)==A-A//b+pair(x+1)-pair(x)-pair(y+1)
                trials+=1
                if c%2==0 and 2*b*(abs(2*B-p)+2*A)<p:
                    D=2*B-p
                    assert U(x)==0
                    assert U(y)==sum(-j<=D<(c-1)*j for j in range(1,2*A//c+1,2))
                    assert U(y)==max(0,(2*A//c+1)//2-((D//(c-1)+1)//2 if D>0 else (-D-1)//2))
                    half+=1
print(trials,'ledgers;',half,'midpoint formulas')
