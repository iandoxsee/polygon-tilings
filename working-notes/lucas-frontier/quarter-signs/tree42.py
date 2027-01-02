from math import gcd, prod
from sympy import isprime
pr=[2,3]+[p for p in range(5,5000) if gcd(p,6)==1]
def l(n):return 7*n.bit_length() if n>1 else 0
def good(row,i,h=1,wide=True):
    W=2**(len(row)-1)
    n=prod(row);D=R=False
    for a in range(i+1):
        ps=row[a:];fac=row[:a];j=len(ps)
        m=prod(fac);f=prod(p-1 for p in fac);k=n//m
        if k<30:break
        c=prod(p-1 for p in ps)
        D|=h*k*119*k > h*(11000+k*((1500 if m==1 else 1000)+500*sum(k//p for p in ps)))+3*k*(100*l(m//gcd(m,6))+8000+350*j)
        Wlog=W*l(n) if wide else W*(max(7,(l(row[1])+3)//4) if row[0]==2 else l(row[0]))
        R|=h*10000*f*c>h*f*(6761*k+101500)+3*(10150*f*(55+l(m//gcd(m,30)))+1000*(Wlog+l(n)))
    return D and R
def tree(r,fac=(),start=0):
    i=len(fac);j=r-i
    if not j:
        yield fac;return
    for o in range(start,len(pr)-j):
        ps=pr[o:o+j]
        row=list(fac)+ps
        if good(row,i):return
        yield from tree(r,fac+(ps[0],),o+1)
    raise ValueError(fac)
if __name__ == '__main__':
    from collections import Counter
    final = [1110,1155,1190,1230,1290,1330,1365,1410,1430,1610,
             1785,1995,2145,2310,2415,2730,3570,3990,4290,4830]
    boxes, missed = [], []
    for r in range(1,10):
        rows=list(tree(r))
        print(r,len(rows),"terminal lists")
        for row in rows:
            n=prod(row)
            if n<=1000 or good(row,r,1,False):
                continue
            for H,A in [(3,3),(6,8),(9,21),(12,55)]:
                if good(row,r,H,False):
                    if all(map(isprime,row)):
                        boxes.append((n,A))
                    break
            else:
                missed.append(n)
    assert sorted(missed)==sorted(final+[1050,1050])
    assert len(set(n for n,A in boxes))==len(boxes)
    print("remaining",sorted(missed))
    print("box counts", sorted(Counter(A for _,A in boxes).items()))
    with open("small42.csv","w") as out:
        print("n,A",file=out)
        for n,A in sorted(boxes):
            print(n,A,sep=",",file=out)
