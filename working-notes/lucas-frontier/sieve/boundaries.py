"""Remaining fixed grid cases after lower-level rigidity. Python 3.10+."""
def grid(m,p):
    # q is an odd representative modulo 2m, with no possible old prime.
    tests=[r for r in range(1,2*m,2) if r%p]
    target=[sum(2*pow(r,-1,v)>v for v in (m,m//p))%2 for r in tests]

    def F(t,r):
        return sum(r*j//m for j in range(1,1+t*m//(2*p)) if j%p)%2

    for q in tests:
        if q%m in (1,m-1):
            continue
        s=pow(q,-1,2*m)
        for t in range(p+1):
            b=t*q%(2*p)
            if all(J==F(t,r)^F(b,s*r)^F(b,s) for r,J in zip(tests,target)):
                yield q,t


def upper(q):
    # N=16q, k=N/4. q is a large enough odd representative modulo 32.
    n=16*q
    for l in range(2,32,2):
        r=1+l*q
        lhs=sum(r*j//n for j in range(1,n//4+1) if j%2 and j%q)%2
        rhs=sum(2*pow(r,-1,v)>v for v in (n,n//2,16,8))%2
        if lhs!=rhs:
            return l
    raise AssertionError(q)


if __name__=="__main__":
    for m,p in [(16,2),(25,5),(27,3),(32,2),(49,7),(64,2)]:
        rows=list(grid(m,p))
        print(m,rows)
        for q,t in rows:
            assert (m,t)==(16,1)
            print(q,"step",upper(32+q))
