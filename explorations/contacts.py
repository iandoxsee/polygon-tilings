"""Finite parts of the interface inequalities. Run with assertions enabled."""
from itertools import product
if not __debug__: raise RuntimeError("enable assertions")
for x,y in product(range(-7,8),repeat=2):
    if (5*x+8*y)%7:continue
    z=(5*x+8*y)//7
    cost=max(0,abs(x)+abs(y)+abs(z)-2)
    assert 7*cost>=max(10*x+9*y,2*x+13*y),(x,y,z,cost)
def bound(x,y):
    return (max(10*x+9*y,2*x+13*y)+6)//7
for m in range(1,11):
    # A side must contain both lengths by the boundary angle count.
    sizes={(i,j) for i in range(1,8*m+1) for j in range(1,5*m+1)
           if 5*i+8*j<=40*m and (40*m-5*i-8*j)%7==0}
    opts={(0,0)}
    for _ in range(3):opts={(i+u,j+v) for i,j in opts for u,v in sizes}
    best=min((bound(13*m-i,13*m-j),i,j,(120*m-5*i-8*j)//7) for i,j in opts)
    print(m,40*m*m,19*m+best[0],best)
    if m==2:assert 19*m+best[0]>=58
