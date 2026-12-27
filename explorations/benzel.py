"""Emit the exact-cover hypergraph on rotation orbits for pentagonal benzels."""
from collections import Counter
import sys
def build(k):
    a=k*(3*k-1)//2
    b=a+k
    cells={(x,y,1-x-y) for x in range(1-b,b+1) for y in range(1-b,b+1)
           for z in (1-x-y,) if min(y-x,z-y,x-z)>=1-a and max(y-x,z-y,x-z)<=b-1}
    assert len(cells)==(4*a*b-a*a-b*b-a-b)//2
    def turn(p):return p[1:]+p[:1]
    def rep(p):
        x,y,z=next(q for q in (p,turn(p),turn(turn(p))) if q[0]>0 and q[1]<=0)
        return x-1,-y
    Q={rep(p) for p in cells}
    assert len(Q)*3==len(cells)
    # Every bone orbit has exactly one member with 3rd coordinate constant.
    E=[]
    for x,y,z in cells:
        triple=[(x+i,y-i,z) for i in (-1,0,1)]
        if all(p in cells for p in triple):
            e=tuple(map(rep,triple))
            if len(set(e))==3:E.append(e)
    return Q,E

def graph(k,mode):
    Q,E=build(k)
    def key(p):
        u,v=p
        x,y,z=u+1,-v,v-u
        return [max(u,v),u+v,x*x+y*y+z*z,max(x,y,z)-min(x,y,z),max(x,y,z),-min(x,y,z),max(3*(u+v),4*u,4*v),max(2*(u+v),3*u,3*v)][abs(mode)-1],u,v
    order=sorted(Q,key=key,reverse=mode<0)
    idx={p:i for i,p in enumerate(order)}
    return len(Q),[sorted(map(idx.get,e)) for e in E]

if __name__=='__main__':
    n,e=graph(*map(int,sys.argv[1:]))
    print(n,len(e))
    for t in e:print(*t)
