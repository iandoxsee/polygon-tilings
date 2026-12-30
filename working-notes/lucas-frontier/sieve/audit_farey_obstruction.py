"""Exact Hamming distance to the full uniform-jump span, on selected grids."""
from math import gcd

def span(basis):
    out = [0]
    for v in basis:
        out += [v^w for w in out]
    return out

def main():
    cases = comparisons = singles = 0
    for ps,N in [((7,11,13),5),((79,97),10),((101,107),12),((3,73,79),10),
                 ((5,43,59),11),((17,907),10)]:
        from math import prod
        m=prod(ps)
        xs=[i for i in range(1,m//2+1) if gcd(i,m)==1]
        scale=2*N*N
        floor=2*len(xs)-scale*2**len(ps)
        assert floor>0
        def word(a,d,b):
            return sum(1<<i for i,x in enumerate(xs)
                       if min(b*x%m,-b*x%m)*d<m*a)
        basis=[(1<<len(xs))-1]
        trials=[]
        for d in range(3,N+1):
            full=0
            aa=[a for a in range(1,(d+1)//2) if gcd(a,d)==1]
            for a in aa:
                full ^= word(a,d,1)
                if len(aa)>1:
                    rows=[word(a,d,b) for b in range(1,N//d+1) if gcd(b,m)==1]
                    trials.extend(span(rows)[1:])
                else:
                    assert full == word(a,d,1)
                    singles+=1
            basis.append(full)
        space=span(basis)
        for trial in trials:
            err=min((trial^w).bit_count() for w in space)
            assert scale*err>=floor, (m,N,err)
            cases+=1
            comparisons+=len(space)
    print("Single-threshold rows, target combinations, comparisons:",singles,cases,comparisons)

if __name__=='__main__':
    main()
