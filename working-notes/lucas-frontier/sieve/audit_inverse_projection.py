"""Direct checks of the interval identities and polynomial encoding.
Ian Doxsee used Astra 6.3 extensively. Python 3.9+ and SymPy.
"""
from sympy import primerange, primitive_root
from projection import divide, mul


def check(q):
    h=q//2
    def mag(y):
        return min(y%q,-y%q)
    def f(u,y):
        return int(mag(y)<=u)
    def pos(y):
        return max(0,y)
    f1=f2=0
    for L in range(h):
        for d in range(1,h+1):
            for e in range(1,h+1):
                a,b,c=sorted([d,e,mag(2*L+1)])
                expected=4*a-2*pos(a+b-c)-2*pos(a+b+c-q)
                actual=sum(f(L,y)^f(L,y+d)^f(L,y+e)^f(L,y+d+e) for y in range(q))
                assert expected==actual
                f1+=1
    for X in range(h+1):
        for Y in range(X,h+1):
            for d in range(1,h+1):
                L=Y-X
                c=mag(X+Y+1)
                expected=2*min(d,L)-pos(L-abs(d-c))-pos(L-mag(d+c))
                actual=sum(f(X,y)^f(Y,y)^f(X,y+d)^f(Y,y+d) for y in range(q))
                assert expected*2==actual
                f2+=1
    g=primitive_root(q)
    H=(1<<h)-1
    W=sum((mag(pow(g,i,q))%2)<<i for i in range(h))
    for j in range(h):
        # Test every column of the projected multiplication map.
        x=pow(g,-j,q)
        direct=sum((mag(pow(g,i,q)*x)%2)<<i for i in range(h))
        assert divide(mul(W,1<<j)^direct,H)[1]==0
    return f1,f2,h


if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions must be enabled")
    rows=[check(q) for q in primerange(5,45)]
    print('mixed / arcs / multiplication columns:',*(sum(x) for x in zip(*rows)))
