"""Independent cubic-family verification. No imports from the other checks.
Use every grid point j/(260^2+1), rather than sweeping sorted thresholds.
"""
from math import gcd


def grid(D,s):
    B=260
    H=B*B+1
    tests=[r for r in range(3,B+1,2) if D%r==0 and s%r!=1]
    assert pow(s,3,D)==1 and gcd(s,D)==1
    top={}
    bottom={}
    goals={}
    for h in range(3):
        # The two terms are the odd lifts of the other two powers.
        a,b=[pow(s,j,D) for j in ((h+1)%3,(h+2)%3)]
        a+=D*(1-a%2)
        b+=D*(1-b%2)
        # H_v(r) by reciprocity against r, taking v>2.
        a+=2*D
        b+=2*D
        goal=0
        for r in tests:
            goal=2*goal+int((2*pow(r,-1,a)>a) != (2*pow(r,-1,b)>b))
        goals[h]=goal
        for parity in [0,1]:
            data=[0]*H
            for r in tests:
                table=[0]
                for j in range(1,r):
                    table.append((table[-1]+parity+(j*a)//r+(j*b)//r)%2)
                data=[2*x+table[r*j//H] for j,x in enumerate(data)]
            top[h,parity]=set(data[:(H+1)//2])
            bottom[h,parity]=set(data)
    for h,g in goals.items():
        for e in [0,1]:
            for v in top[h,e]:
                assert v!=g and v!=g^((1<<len(tests))-1)
                for j in range(3):
                    if h!=j:
                        assert v^g not in bottom[j,e]
    print(D,s,len(tests),"passed",flush=True)


if __name__=="__main__":
    for s in [6106,114676,159721,196186,241231,526516,613141,658186]:
        grid(855855,s)
    grid(77805,30046)
