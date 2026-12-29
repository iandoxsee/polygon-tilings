"""Python 3.10+, SymPy. Check the central-digit obstruction without assuming it."""
from math import prod,gcd
from sympy import primerange,divisors,factorint,sqrt_mod,mobius

def test(q,a,r):
    M=2*a
    D=(q-1)//(8*a)
    assert q==8*a*D+1 and r*r%q==q-1
    S=set(i for i in range(1,M) if gcd(i,M)==1)
    c=set()
    for w in divisors(a):
        c.symmetric_difference_update(range(w,M,2*w))
    assert S==c
    assert 6*sum(i*i for i in S)==2*M*M*len(S)+M*int(mobius(M))*len(S)
    R=set((r*i)%q for i in S)
    L=S^{(i+r*M)%q for i in S}
    A=R^{(i+M)%q for i in R}
    assert A=={(r*i+M)%q for i in L} and A!=L
    f=tuple(map(int,divisors(a)))
    def W(x):
        return sum(((x*w%q)>q//2)^((2*x*w%q)>q//2) for w in f)%2
    assert any(W(i)!=W(i*r) for i in range(1,q//2+1))
    if len(L)==2*len(S):
        d=sum(i*i for i in L)-sum(i*i for i in A)
        assert d%q and (d-4*sum(i*i for i in S)+2*M*M*len(S))%q==0
        return 0
    tau=M*r%q
    if tau%2:
        r=q-r
        tau=q-tau
        L=S^{(i+tau)%q for i in S}
    k=tau//2
    assert tau==2*k<M and r==q-8*D*k and 1 in L
    if r>=2*k:
        assert (M+r)%q not in L
        return 1
    t=4
    while r*t<=2*(a+k):
        t*=2
    x,y=a-t//2,a+t//2
    assert x in L and y in L and 2*(a+k)<r*t<q
    assert (M+x*r)%q not in L or (M+y*r)%q not in L
    return 2 if t==4 else 3

if __name__=='__main__':
    assert __debug__
    ans=[0]*4
    small=0
    for q in primerange(17,25001):
        if q%8!=1:continue
        r=int(sqrt_mod(-1,q))
        for a in divisors((q-1)//8):
            if a<=1 or a%2==0 or prod(factorint(a))!=a:continue
            ans[test(q,a,r)]+=1
            small+=q<=8*a*a
    print('Pairs, previously open bound, disjoint, overlap at 1, t=4, larger t:',
          sum(ans),small,*ans)
