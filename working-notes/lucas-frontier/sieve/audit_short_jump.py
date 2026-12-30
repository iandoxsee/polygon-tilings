"""Finite arithmetic and mask checks for short-jump.md. Python 3, no dependencies."""
from math import gcd

def rem(u,v):
    while u.bit_length()>=v.bit_length():
        u ^= v << (u.bit_length()-v.bit_length())
    return u

def example():
    q=8831
    assert all(q%i for i in range(2,95))
    for r in range(3,q,2):
        if len({pow(r,i,q) for i in range(q-1)})==q-1: break
    poly,logs=0,{}
    for i in range(q//2):
        j=pow(r,i,q)
        logs[min(j,q-j)]=i
        poly |= (r*j//q % 2)<<i
    f=1|(1<<(q//2))
    while poly:
        f,poly=poly,rem(f,poly)
    assert f==31 and logs[2]%5==logs[3]%5
    mins=[min(i for i in logs if logs[i]%5==j) for j in range(5)]
    assert sum(mins)==55
    print('prime, generator, gcd bits, class minima',q,r,bin(f),mins)
    for Q in range(3,q,2):
        a,b=0,1
        for H in range(1,70):
            a,b=b,(b-Q*a)%q
            if not a: break
        if H==69 and not a: break
    assert H==69 and not a and Q>=3 and (1-4*Q)%q
    print('first occurrence P,Q,H',1,Q,H)

def audit(q,a,slopes):
    assert all(q%i for i in range(2,int(q**0.5)+1))
    full=(1<<(q//2))-1
    def bits(x):
        return 1<<(min(x,q-x)-1)
    inv=[pow(i,-1,q) for i in slopes]
    columns=[0]*len(slopes)
    refs=[columns.copy()]
    def toggle(k):
        if k%q and gcd(k,a)==1:
            for j,w in enumerate(inv):
                columns[j]^=bits(k*w%q)
    for k in range(1,a*q//3+1):
        toggle(k)
        if k in (a*q//6,a*q//3):
            refs.append(columns.copy())
    columns=[0]*len(slopes)
    count=0
    for k in range(a*q//2+1):
        toggle(k)
        for ref in refs:
            vals=[u^v for u,v in zip(columns,ref)]
            if not vals[0]:
                assert all(not x for x in vals)
                continue
            count+=1
            span={0}
            for v in vals:
                assert (v^full) not in span
                span|={z^v^full for z in span}
    print(q,a,slopes,'nonzero comparisons',count)

if __name__=='__main__':
    example()
    audit(5501,5,[3,4,6])
    audit(1151,3,[2,3])
    audit(8831,69,[2,3])
