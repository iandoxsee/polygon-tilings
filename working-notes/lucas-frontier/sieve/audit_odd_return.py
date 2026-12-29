"""Signatures of projected cyclotomic units. Standard library only."""
from collections import Counter

def primes(n):
    sieve=bytearray(b'\1'*(n+1))
    for p in range(2,n+1):
        if sieve[p]:
            yield p
            for i in range(2*p,n+1,p):
                sieve[i]=0

def binary_rank(rows):
    pivots={}
    for x in rows:
        while x and x.bit_length() in pivots:
            x^=pivots[x.bit_length()]
        if x:
            pivots[x.bit_length()]=x
    return len(pivots)

def signatures(q,d):
    assert (q-1)%(2*d)==0
    # Find one generator of the order-d quotient.
    def order_d(a):
        b=pow(a,(q-1)//d,q)
        return all(pow(b,i,q)!=1 for i in range(1,d))
    u=next(a for a in range(2,q) if order_d(a))
    reps=[j for j in range(1,(q+1)//2) if pow(j,(q-1)//d,q)==1]
    cols=[]
    for i in range(d):
        a=pow(u,i,q)
        col=[min(r,q-r) for j in reps if (r:=a*j%q)]
        cols.append(col)
    assert sorted(sum(cols,[]))==list(range(1,(q+1)//2))
    labels=[-1]
    matrix=[[1]*d]
    for j in range(1,d):
        a=pow(u,j,q)
        if a%2==0:
            a+=q
        labels.append(a)
        matrix.append([sum(a*i//q for i in col)%2 for col in cols])
    rank=binary_rank(sum(x<<i for i,x in enumerate(row)) for row in matrix)
    return labels,matrix,rank

if __name__=='__main__':
    totals=Counter()
    for q in primes(50000):
        if q%24!=23 or q%5!=1 or pow(7,(q-1)//2,q)!=1:
            continue
        labels,matrix,r=signatures(q,5)
        totals[r,pow(3,(q-1)//5,q)==1]+=1
        if q<=400 or r<5:
            print(q,labels,matrix,r)
    print('Counts by (rank, 3 a fifth power)',sorted(totals.items()))

# Exact finite examples of grouping and the Gram bound with equal weights.
if __name__=='__main__':
    from random import Random
    from itertools import combinations
    from math import prod
    from collections import defaultdict
    rng=Random(311)
    tests=0
    for d,b,classes in [(13,2,1),(17,3,8),(21,3,8),(19,4,16)]:
        m=2*d
        for case in range(10):
            signs=[[rng.choice([-1,1]) for _ in range(m)] for _ in range(d)]
            tags=[rng.randrange(classes) for _ in range(d)]
            groups=defaultdict(list)
            for subset in combinations(range(d),b):
                tag=0
                for i in subset:
                    tag^=tags[i]
                groups[tag].append(subset)
            group=max(groups.values(),key=len)
            assert len(group)>=2*m
            vectors=[sum((prod(signs[i][v] for i in s)==-1)<<v for v in range(m)) for s in group]
            score,i,j=max((abs(m-2*(vectors[i]^vectors[j]).bit_count()),i,j)
                          for i,j in combinations(range(len(group)),2))
            assert 2*score**2>=m
            T=set(group[i])^set(group[j])
            assert 2<=len(T)<=2*b and len(T)<d
            assert score==abs(sum(prod(signs[i][v] for i in T) for v in range(m)))
            tests+=1
    print('Grouped sign-vector checks',tests)
