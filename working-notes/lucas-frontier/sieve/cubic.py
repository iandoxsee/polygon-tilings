"""Certify arbitrary length products in residue classes of order three.
No prime enumeration, no bound on the number of primes or their powers.
"""
from compress import lists,target


def verify(D,s,cap):
    if D%2!=1 or s% D==1 or pow(s,3,D)!=1:
        raise ValueError("Expected an odd modulus and a class of order three")
    rlist = [r for r in range(3,cap+1,2) if D%r==0 and s%r!=1]
    S=s+D*(1-s%2)
    top=[]
    bottom=[]
    goal=[]
    for h in range(3):
        rows=[(r,{pow(S,(h+i)%3,2*r) for i in (1,2)}) for r in rlist]
        top.append(lists(rows,True))
        bottom.append(lists(rows,False))
        goal.append(sum(target(c,r,False,False)<<i for i,(r,c) in enumerate(rows)))
    failures=[]
    for h in range(3):
        for squarefree in (False,True):
            g=goal[h]^((1<<len(rlist))-1 if squarefree else 0)
            if any(g in x for x in top[h]):
                failures.append((h,"single",squarefree))
        for shift in (1,2):
            low=bottom[(h-shift)%3]
            if any((goal[h]^u) in low[e] for e in range(2) for u in top[h][e]):
                failures.append((h,"paired",shift))
    return len(rlist),failures


if __name__=="__main__":
    D=9*5*7*11*13*19
    for s in range(1,D):
        if pow(s,3,D)==1 and all(s%d!=1 for d in [9,7,13,19]) and s<pow(s,2,D):
            print(D,s,pow(s,2,D),*verify(D,s,260))
    print("smaller example",*verify(77805,30046,260))
