"""Independent integer checks on the projections and the sign equations.
No external packages. Run python3 -B audit_lifted_digits.py.
"""
from math import isqrt

def primes(n):
    for q in range(3,n,2):
        if all(q%d for d in range(3,isqrt(q)+1,2)):
            yield q

def signs(q,m):
    """All odd unit multipliers at the top level, all possible cutoffs."""
    h=m//2
    cand={(b,E):set(range(h+1)) for b in (0,3,6) for E in (0,1)}
    for r in range(1,2*m,2):
        if not r%q: continue
        lam=int(pow(r,q//2,q)!=1)
        rows=[0]
        for j in range(1,h+1):
            rows.append(rows[-1] ^ (int((r*j//m)%2) if j%q else 0))
        for b,E in cand:
            target=rows[m//b if b else 0] ^ (E*lam)
            cand[b,E]={j for j in cand[b,E] if rows[j]==target}
    assert cand[0,0]=={0} and cand[0,1]=={h}
    for b in (3,6):
        k=m//b
        expected={k}
        if k%q==0:expected.add(k-1)
        if (k+1)%q==0:expected.add(k+1)
        if q>=7:assert expected=={k}
        assert cand[b,0]==expected and not cand[b,1],(q,m,b,cand[b,0])
    return 6*(h+1)

def projection(q,m):
    """Check cancellation of both base floors for every prefix, not just survivors."""
    D=m//q
    h=q//2
    for a in range(2,2*q,2):
        x=(-pow(a,-1,q))%q
        r=1+a*D
        R=2*r+m
        seen=[]
        base=pair=0
        for J in range(m//2+1):
            if J%q:
                p=r*J//m - a*J//q
                base^=p%2
                pair^=(p+R*J//m-2*a*J//q)%2
            d,b=J//D,J%q
            l=(2*J+D)//(2*D)
            S=sum((u*x%q)<=b for u in range(1,d+1))
            O=sum(((u*x%q)<=b)+((u*x%q)>h) for u in range(-h,l-h))
            seen.append((base ^ (S%2),pair ^ (O%2)))
        if a==2:first=seen
        assert seen==first,(q,m,a)
    return (q-1)*(m//2+1)

def reduced(q):
    """Test (2) independently on every admissible leading digit and orientation."""
    h=q//2
    def bits(values):
        v=next(values)
        return sum((u^v)<<x for x,u in enumerate(values))
    lam=bits(int(pow(x,h,q)!=1) for x in range(1,q))
    def tables(b):
        A=[0]*(h+1)
        B=[0]*(h+1)
        for i in range(1,h+1):
            A[i]=A[i-1]^bits(int(i*x%q<=b) for x in range(1,q))
            B[i]=B[i-1]^bits((int((i-1-h)*x%q<=b)^int((i-1-h)*x%q>h)) for x in range(1,q))
        return A,B
    tabs={b:tables(b) for b in (0,h,q-1,q//3,q//6,q-1-q//3,q-1-q//6)}
    count=0
    for den in (0,3,6):
        c=q//den if den else 0
        l0=(2*q+den)//(2*den) if den else 0
        for b0 in ({c,q-1-c} if den else {0}):
            for b in ({c,q-1-c} if den else {0,h,q-1}):
                E=int(not den and b==h)
                for d in range(h+1):
                    for l in range(d,min(h,d+1)+1):
                        count+=1
                        if tabs[b][0][d]^tabs[b0][0][c]^E*lam:continue
                        if tabs[b][1][l]^tabs[b0][1][l0]:continue
                        if den:assert (b,d,l)==(b0,c,l0)
                        elif E:assert d==h
                        else:assert l==0
    return count

if __name__=='__main__':
    n1=n2=0
    for q in primes(40):
        m=q*q
        while m<1600:
            n1+=signs(q,m)
            n2+=projection(q,m)
            m*=q
    print('direct cutoff/reference/bit triples',n1)
    print('projection checks',n2)
    print('reduced cases',sum(reduced(q) for q in primes(401) if q>=7))
