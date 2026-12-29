from sympy import primerange

def check(q):
    h,s=q//2,q//3
    T=h-s
    v=(T&-T).bit_length()-1
    w=T>>v
    beta=(q-6*T)*pow(2**(v+2),-1,9)%9
    count=0
    for j in range(min(3,v+2)):
        d=2**(v+2-j)
        r=pow(d,-1,q)
        for x in range(1,2*T,2):
            c=(d*r-1)//q
            assert (r*x*9//q-r*x//q)-(9*c*x//d-c*x//d)==int(9*x>q and (9*x-q)%d==0)
        C=sum(1 for i in range(1,(2*q-1)//d+1) if (q+d*i)%9==0)
        assert C==sum(1 for z in range(3*2**j*w) if (z-2**j*beta)%9==0)
        count+=C%2
    assert count
    # direct applications of F3 and F9, no lowbit assumptions
    test=[True]*(T+1)
    for m in (3,9):
        for p in range(1,v+3):
            d=2**p
            r=pow(d,-1,q)
            b=0
            for L in reversed(range(T)):
                x=2*L+1
                b^=(r*m*x//q-r*x//q)%2
                if b:test[L]=False
    assert not any(test[:h-4*q//9])
    return h-4*q//9

if __name__=='__main__':
    print(sum(check(q) for q in primerange(5,10000)))
