"""Exact parity test for all pairs of cutoffs on the stated grids. Python 3."""
from math import gcd
from collections import Counter


def test(q,j,A):
    m = q**j
    r = next(x for x in range(1,m) if (x*x+1)%m == 0)
    ys = [x for x in range(1,m//2+1) if x%q]
    lifts = [u for u in range(1,2*m,2) if u%q]
    sign = {y:sum(((u*y//m)%2)<<i for i,u in enumerate(lifts)) for y in ys}
    target = sum((pow(u,(q-1)//2,q) != 1)<<i for i,u in enumerate(lifts))
    def fold(x):
        t = x%m
        return min(t,m-t)
    turn = {y:(1<<y)^(1<<fold(r*y)) for y in ys}
    ones = sum(1<<y for y in ys)
    # The interval contains signed positions through +/-k. One complete
    # period A*m cancels by reflection, so only this many cutoffs are needed.
    data = Counter()
    sig = dif = 0
    for k in range(A*m):
        if k%q and gcd(k,A)==1:
            y = fold(k)
            sig ^= sign[y]
            dif ^= turn[y]
        data[sig,dif]+=1
    matches = [sum(count*data.get((s^target,d^bit),0) for (s,d),count in data.items())
               for bit in (0,ones)]
    return (A*m)**2, sum(matches)


if __name__ == '__main__':
    for q,j in [(5,2),(5,3),(13,2),(13,3),(17,2),(29,2),(37,2),(41,2)]:
        cases = [test(q,j,A) for A in (3,6,7,11,15) if A<=q+1 and gcd(A,q)==1]
        print(q,j,len(cases),sum(v[0] for v in cases),sum(v[1] for v in cases))
