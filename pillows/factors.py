"""Small rational triple values, tested by the trace of a square."""
from math import gcd


def trace_table(d):
    # Trace of each d-th root from Q(zeta_d), by Mobius inversion.
    mu = [0]*(d+1)
    mu[1] = 1
    for a in range(1,d+1):
        for b in range(2*a, d+1, a):
            mu[b] -= mu[a]
    ans = [0]*d
    for q in range(1,d+1):
        if d%q == 0:
            for j in range(0,d,q):
                ans[j] += q*mu[d//q]
    assert ans[0] == sum(gcd(i,d) == 1 for i in range(d))
    return ans


def classify():
    seen = {}
    for d in range(3,841):
        if all((210*k)%d for k in range(1,5)):
            continue
        tr = trace_table(d)
        for a in range(1,d//3+1):
            for b in range(a,(d-a)//2+1):
                c = d-a-b
                if gcd(a,b,d) != 1:
                    continue
                # Cyclic gaps a,b,c. The six ratios have exponents +/- a,b,c.
                r = (a,b,c,-a,-b,-c)
                s = sum(tr[i] for i in r)
                if s not in (-tr[0],0):
                    continue
                t = sum(tr[(i+j)%d] for i in r for j in r)
                if t*tr[0] == s*s:
                    value = 3 + s//tr[0]
                    seen.setdefault((value,d,len({a,b,c}) < 3), (a,b,c))
    assert set(seen) == {(2,7,False),(2,12,False),(2,30,False),(3,8,False)}
    print('Pillows: (value, order, symmetric) and one gap triple each', seen)




def small(n):
    # Multiply fixed factors in Z[z,t]/(z^n-1), then take the mean over z.
    v = [[1]+[0]*(n-1)]
    for j in range(1,(n+1)//2):
        v.append([0]*n)
        for k in range(len(v)-1,0,-1):
            prev = v[k-1]
            for i in range(n):
                v[k][i] += sum(prev[(i+s)%n] for s in (0,0,0,j,j,-j,-j,2*j,-2*j))
    tr = trace_table(n)
    s = []
    for row in v:
        c,r = divmod(sum(x*y for x,y in zip(tr,row)),tr[0])
        assert not r
        s.extend([c,0])
    while s[-1] == 0:
        s.pop()
    return s


def compare(limit=12):
    from check import polynomial, quotient
    s, big = {}, {}
    for n in range(4,limit+4):
        s[n] = small(n)
        v = quotient(s[n], polynomial(n-3))
        assert v and len(v)%2 and v[0] == 1
        b = [1]
        for i in range(1,len(v)//2+1):
            z = v[i]-sum(b[j]*b[i-j] for j in range(1,i))
            assert z >= 0 and z%2 == 0
            b.append(z//2)
        assert quotient(b,v) == b
        big[n] = b
    for m in s:
        for n in s:
            expect = (m <= 5 or (m == 6 and n >= 6 and n%2 == 0)
                      or (m == 7 and any(n%d == 0 for d in (7,12,30)))
                      or n%m == 0)
            for table, ok in ((s,n%m == 0),(big,expect)):
                q = quotient(table[m], table[n])
                assert (q is not None) == ok and (not ok or min(q) >= 0)
    print(f'Pillows: both factors checked over {limit**2} ordered pairs')


if __name__ == "__main__":
    classify()
    compare()
