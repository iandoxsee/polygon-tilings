"""Exact integer tests below the analytic threshold, plus direct geometry controls."""
from family import make,SHIFTS
from verify import check
if not __debug__:raise RuntimeError('assertions required')

a=[1,0,-1,-1,1]
while len(a)<1202:
    a.append(a[-1]-a[-2]+a[-4]-a[-5])
P=list(zip(a,a[1:]))
def test(h):
    w=[P[h-1][i]-P[h-2][i]-P[h-3][i]+P[h-4][i] for i in (0,1)]
    s=[w[0]*y-w[1]*x for x,y in reversed(P[:h+1])]
    X=s[1]-s[3]
    Y=s[1]+s[6]
    Q=X-s[0]
    t=[abs(s[j]) for j in range(h) if h-j not in (4,5)]+[abs(x) for x in (X,Y,Q)]
    return 0 not in t and len(set(t))==len(t)==h+1
bad=[h+2 for h in range(9,1201) if not test(h)]
print('Failed determinant tests at hexagon orders',bad)
assert bad==[12,13,14,16,17,27,41]
for n in (11,14,15,17,20,23,27,41,61,123,1201,1202,1203):
    for shape,shift in SHIFTS.items():
        print(check(make(shape,n+shift)))
print('Small-order and alternate template checks passed.')
