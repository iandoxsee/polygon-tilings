"""Direct tests of the paired sign argument. Requires the check-basics.py."""
if not __debug__:
    raise RuntimeError("Enable assertions")
from runpy import run_path
from math import isqrt
from collections import Counter
from pathlib import Path
env=run_path(str(Path(__file__).with_name('check-basics.py')))
rows,swap,add=(env[s] for s in ('rows','swap','add'))
def S(u,v,k,d):
    assert (u*d-v*k)%2
    bit=0
    while k:
        z=u//k
        u-=z*k
        v=(v-z*d)%8
        if z%2:bit^=add(rows(k,d))
        bit^=swap(rows(u,v),rows(k,d))
        u,k,v,d=k,u,d,v
    return bit
def A(x):return x if x%4==1 else -x
def test(r,q,b):
    a=(r&-r).bit_length()-1
    odd=r>>a
    ms=[1]
    for i in range(3,odd+1,2):
        if odd%i==0:
            ms+=[m*i for m in ms]
            while odd%i==0:odd//=i
    w=(r>>a)//ms[-1]*q**(b-1)
    def V(m):
        j=A(w*m)
        if a<2:return j,2-2*a
        return j<<(a-2),j
    for t in range(1,2001):
        k,d=(8*A(w)*t,1) if a<=2 else (A(w*(2*t+1)),2)
        val=0
        for m in ms:
            x,y=V(m),V(q*m)
            bit=S(*x,k,d)
            assert S(*x,q*k,d)==S(*y,q*k,d)==bit
            val^=bit^S(*y,k,d)
        if val:return min(3,a),t
    raise AssertionError((r,q,b))
if __name__=='__main__':
    count=Counter()
    bound=0
    for q in range(17,10001,8):
        if any(q%i==0 for i in range(3,isqrt(q)+1,2)):continue
        x,y=0,1
        for r in range(1,q):
            if y==0:break
            x,y=y,(x+2*y)%q
        assert not y and (q-1)%(2*r)==0
        for b in (1,2,3):
            index,t=test(r,q,b)
            count[index]+=1
            bound=max(bound,t)
    print('Cases a=0,1,2,>=3',sorted(count.items()),'max first witness position',bound)
    for r,q in [(35,1800193921),(41,1746860020068409)]:
        x,y=0,1
        for _ in range(r-1):
            assert y
            x,y=y,(x+2*y)%q
        assert y==0
        print('r,q,case,first position',r,q,*test(r,q,1))
