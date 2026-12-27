"""Check the predicted set of unlabelled, oriented layouts at each side length."""
import subprocess,sys,json
from six_catalogue import change
def predicted(n):
    def bounds(poly,k,m,t):
        pts=[change(p,k,m) for p in poly]
        return tuple(t*f(a) for a in zip(*[(x,y,x+y) for x,y in pts]) for f in [min,max])
    return {tuple(sorted(bounds(p,k,m,n//a['side']) for p in a['polygons']))
            for a in catalogue if n%a['side']==0 for k in range(6) for m in range(2)}
catalogue=json.load(open('six-layouts.json'))
for n in range(1,int(sys.argv[2])+1):
    text=subprocess.check_output([sys.argv[1],str(n)],stderr=subprocess.DEVNULL,text=True)
    seen=set()
    for line in text.splitlines():
        nums=list(map(int,line.split()))
        assert len(nums)==36
        row=tuple(sorted(tuple(nums[i:i+6]) for i in range(0,36,6)))
        assert row not in seen
        seen.add(row)
    expect=predicted(n)
    assert seen==expect,(n,len(seen),len(expect),seen-expect,expect-seen)
    print(n,len(seen),'matched',flush=True)
