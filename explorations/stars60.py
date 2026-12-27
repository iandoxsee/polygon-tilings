"""Local edge consistency for 60 degree R=2B."""
D=[1,3,3,5,2,4,7,9,6,8,11,9,0,10]
def data(s):
    h=[t%12 for i,d in enumerate(D) for t in ((d,d,d+s) if i%2 else (d+s,d,d))]
    q=[(6-(d-h[i-1]))%12 for i,d in enumerate(h)]
    return q
def solve(s):
    q=data(s)
    A=q+q[::-1]
    n=len(q)
    idx=range(2*n)
    def prev(i):return i//n*n+(i-1)%n
    def nxt(i):return i//n*n+(i+1)%n
    # P[i,j] means outgoing segment i of first matched to outgoing j of second, opposite directions.
    P={(i,j) for i in idx for j in idx}
    while True:
        def ok(i,j):
            # start of i, end of j. remaining star from i-1 to j+1
            a,b=prev(i),nxt(j)
            c=12-A[i]-A[b]
            if c==0:return (a,b) in P
            if c<3:return False
            for k in idx:
                if (a,k) not in P:continue
                if c==A[k] and (prev(k),b) in P:return True
                if c==6 and A[k]==3:
                    if any(A[l]==3 and (prev(k),l) in P and (prev(l),b) in P for l in idx):return True
            return False
        Q={(i,j) for i,j in P if ok(i,j) and ok(j,i)}
        def typ(i):return 'vbmrmb'[(i if i<n else 2*n-1-i)%6]
        def bad(i,j):return (typ(i)=='r' and typ(nxt(j))=='b') or (typ(i)=='b' and typ(nxt(j))=='r')
        print(len(Q),sum(bad(i,j) for i,j in Q))
        if Q==P:
            assert len(Q)==372 and not any(bad(i,j) for i,j in Q)
            break
        P=Q
    return P
if __name__=='__main__':
    for s in (2,-2): print(data(s));solve(s)
