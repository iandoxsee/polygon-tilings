"""All relations of length at most three, using any of the three levels."""
from math import gcd

def count(p,s):
    m=p*s
    units=[j for j in range(m) if gcd(j,m)==1]
    rows=[]
    flips=[[] for _ in range(m//2+1)]
    for d in [p,s,m]:
        for u in range(2,d):
            if gcd(u,d)>1:
                continue
            w=0
            for j in units:
                v=(u-1)*j
                w|=((v//d+u*j//d+j//d)%2)<<j
                if v%d:
                    for a in range(d-v%d,len(flips),d):
                        flips[a].append((len(rows),1<<j))
                    for a in range(d,len(flips),d):
                        flips[a].append((len(rows),1<<j))
            rows.append(w)
    hits=0
    for a,updates in enumerate(flips):
        for i,b in updates:
            rows[i]^=b
        seen=set(rows)
        if (0 in seen or len(rows)!=len(seen) or
            any(x^y in seen for i,x in enumerate(rows) for y in rows[:i])):
            hits+=1 if 2*a==m-1 else 2
    return hits

if __name__=='__main__':
    for p,s in [(5,7),(7,11),(11,13),(13,17),(17,19),(19,23),(23,29)]:
        print(p,s,count(p,s),p*s,flush=True)
