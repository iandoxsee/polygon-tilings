"""Check example, telescoping, and independence of a pair of steps."""
from sympy import isprime, n_order, primerange
p,q=7,170000000000959
h=q//2
assert isprime(q) and q%4==3 and q%7==2 and q>216**6
assert pow(p,3,q) not in {a*pow(b,c,q)%q for a in (-1,1) for b in (2,5) for c in (3,-3)}
assert n_order(2,q)==h//3 and n_order(7,q)==2*h//3
assert n_order(2,h)==n_order(2,h//3)==3455284552860
assert pow(2,3455284552860//2,h)==h//3-1
for a in (1,2):
    for sign in (1,-1):
        terms=set()
        for i in range(1,200):
            k=6*i-3+sign*a
            for y in (k,-k):
                terms^={y+3,y-3}
            c=6*i+sign*a
            assert terms=={a,-a,c,-c}
print("sample and 796 expansions passed")
count=0
exceptions=[]
for q in primerange(7,300):
    h=q//2
    for p in range(1,h+1):
        if p in {a*pow(b,c,q)%q for a in (-1,1) for b in (1,2,5) for c in (-1,1)}:continue
        f,g=[0],[0]
        for i in range(1,h+1):
            f.append(f[-1]^(1<<i))
            g.append(g[-1]^(1<<min(p*i%q,-p*i%q)))
        for d in (3,6):
            s=q//d
            if {x^f[s] for x in f}&{x^g[s] for x in g}!={0}: exceptions.append((q,p,d))
            count+=1
print(count,"pairs of steps and references")
assert exceptions==[(17,4,3),(29,12,3),(41,11,6),(41,15,6),(73,27,6)]
print("small counterexamples without a lower bound",exceptions)
