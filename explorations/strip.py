"""Transitive strip tests modulo a primitive horizontal period."""
from itertools import product
from collections import Counter

def find(top):
    out = Counter()
    for counts in product((0,1,2),repeat=top):
        present = tuple(i for i,n in enumerate(counts,1) if n)
        if not present:continue
        m=max(present)
        A=sum(i*i*n for i,n in enumerate(counts,1))
        for W in range(m+1,A//m+1):
            if A%W:continue
            H=A//W
            grid=[0]*W
            avail=list(counts)
            placed=set()
            def rec():
                h=min(grid)
                if h==H:
                    doubles=[s for s in present if counts[s-1]==2]
                    if not doubles:
                        out[present,'translations']+=1
                        return
                    for sign in (1,-1):
                        for r in range(W) if sign==-1 else sorted({0,W//2}):
                            if sign==1 and 2*r%W:continue
                            def image(x,y,s):
                                return ((x+r if sign==1 else r-x-s)%W,H-y-s,s)
                            if all(image(*t) in placed and (t[2] not in doubles or image(*t)!=t) for t in placed):
                                out[present,'glide' if sign==1 and r else 'mirror' if sign==1 else 'half-turn']+=1
                                break
                    return
                for x in (range(W) if h and max(grid)==h else [next((i for i in range(W) if grid[i]==h and grid[i-1]!=h),0)]):
                    for s in present:
                        if not avail[s-1] or h+s>H:continue
                        if any(grid[(x+j)%W]!=h for j in range(s)):continue
                        if any(p in placed for p in [((x-s)%W,h,s),((x+s)%W,h,s),(x,h-s,s)]):continue
                        for j in range(s):grid[(x+j)%W]+=s
                        avail[s-1]-=1
                        placed.add((x,h,s))
                        rec()
                        placed.remove((x,h,s))
                        avail[s-1]+=1
                        for j in range(s):grid[(x+j)%W]-=s
            rec()
    print('Sizes, type, rooted records')
    for (s,t),n in sorted(out.items()):print(s,t,n)
    return set(s for s,t in out)
if __name__=='__main__':
    import sys
    a=find(7 if "--seven" in sys.argv else 6)
    assert a=={(1,2,3,4),(1,3,4,5,6)}
    assert all(2 not in s or 6 not in s for s in a)
    assert all(1 in s for s in a)
