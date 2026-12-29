from math import gcd
def total(q,u,k):
    return sum(max(0,k-i*q//(2*u)) for i in range(1,u))%2
def allows(q,b,M=9):
    h,s,t=q//2,q//3,q//6
    a=q//b
    if b==6 and t%4 in [1,2]: return False
    L=(h-s)%2 if b==3 else 0
    return any(all((total(q,u,a)^L*(1-u%2))==e*total(q,u,h) for u in range(1,M+1)) for e in range(2))
if __name__=='__main__':
    units=[q for q in range(1,20160) if gcd(q,20160)==1]
    print(len(units))
    for b in [3,6]:
        ok=[q for q in units if allows(q,b)]
        print(b,len(ok),ok[:16])
        print("M=3..9", [sum(allows(q,b,M) for q in units) for M in range(3,10)])
    # Independent floor sums and a sample periodicity check.
    from sympy import primerange
    for q in primerange(11,600):
        h=q//2
        for u in range(1,10):
            value=0
            for j in range(1,h+1):
                value^=((q+2*u)*j//q-(q+2)*j//q)&1
                assert value==total(q,u,j)
            for b in [3,6]:
                assert allows(q,b)==allows(q+20160,b)
    print('Direct floor summation through 599 passed.')
