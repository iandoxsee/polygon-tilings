"""Reproduce the finite reductions and check the original floors separately."""
def count(M,a,d,m):
    # Number of 0 < di <= M with m dividing a+di.
    assert M >= 0
    residue=(-a*pow(d,-1,m)-1)%m+1
    return (M//d-residue)//m+1

def nine(q,L,d):
    return (count(q,2*q,d,9)+count(max(0,18*L-q),q,d,9))%2

def five(q,L,d):
    if d==1:
        return (q//6-q//10+count(max(0,10*L-q),q,2,5))%2
    return (int(d==8)+count(max(0,10*L-q),q,d,5))%2

def finite():
    remain=[]
    for v in range(1,11):
        survivors=[]
        for side in [False,True]:
            for W in (55,57,59):
                for e in (-5,-1,1,5):
                    q=12*(2**v)*W+e
                    for l in ((55,57) if side else (11,13)):
                        L=(2**v)*l
                        assert (18*L>q)==side
                        if not any(nine(q,L,2**(v+2-j)) for j in range(min(4,v+2))):
                            survivors.append((side,q%144,L%8))
        print(v,survivors)
        assert v==1 or not survivors
        remain.extend(survivors)
    for side,q0,L0 in remain:
        for a in range(5):
            q=q0+144*a+720
            if not q%5:continue
            L=L0+8*(q//80+1)
            assert 10*L>q
            values=[five(q,L,d) for d in (1,2,4,8)]
            print(q0,L0,q%5,values)
            assert len(set(values))>1

def check(q):
    h,s,t=q//2,q//3,q//6
    test=[True]*(h-s)
    def F(m,r,x):
        return (m*r*x//q-r*x//q)%2
    for m in [3,9,5]:
        for i in range(q.bit_length()+2 if m!=5 else 4):
            d=2**i
            r=pow(d,-1,q)
            total=sum(F(m,r,x) for x in range(2,2*t+1,2))%2
            for L in range(h-s):
                if L:total^=F(m,r,2*L-1)
                if not i:
                    if not L:initial=[]
                    initial.append(total)
                B=t+t%2
                if B%4==0 and B and L and 2*(L&-L)==(B&-B):
                    if m==9 and 2<=d<=2*(B&-B):
                        assert total==nine(q,L,d)
                    if m==5 and B%8==4:
                        assert total==five(q,L,d)
                if initial[L]!=total:test[L]=False
    assert not any(test),(q,test)
    return h-s

if __name__=='__main__':
    from sympy import primerange
    finite()
    print(sum(check(q) for q in primerange(7,2000)))
