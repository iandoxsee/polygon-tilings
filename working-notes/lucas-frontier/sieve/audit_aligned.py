"""Integer diagnostics for aligned.md. Python 3 with SymPy.
Use the additive group ring Z[X]/(X^p-1), then subtract the
coefficient of X^(p-1) from all coordinates to reduce modulo Phi_p.
"""
from itertools import combinations, product
from sympy import cyclotomic_poly, Poly, symbols, primitive_root, mobius

X=symbols('X')


def coeff(k):
    return list(map(int, reversed(Poly(cyclotomic_poly(k, X), X).all_coeffs())))


def canon(a):
    return tuple(x-a[-1] for x in a[:-1])


def piece(p,k,I):
    c=coeff(k) if k>1 else [1,-1]
    A=[[1]+[0]*(p-1)]
    for j in I:
        R=[[0]*p for _ in range(len(A)+len(c)-1)]
        for i,a in enumerate(c):
            if not a: continue
            r=j*i%p
            for t,u in enumerate(A):
                v=R[t+i]
                for b,val in enumerate(u[-r:]+u[:-r]):
                    v[b]+=a*val
        A=R
    return list(map(canon,A))


def trace_eval(F,c):
    # Compute X^(-d/2)F at X+1/X=c by exact inverse pairing.
    h=len(F)//2
    a=list(F[h])
    u,v=2,c
    for j in range(1,h+1):
        a=[x+v*y for x,y in zip(a,F[h+j])]
        u,v=v,c*v-u
    return tuple(a)


def check(p,k,g):
    assert (p-1)%(2*g)==0
    r=int(primitive_root(p))
    J={pow(r,g*i,p) for i in range((p-1)//g)}
    sets=[{j*pow(r,s,p)%p for j in J} for s in range(g)]
    assert set().union(*sets)==set(range(1,p))
    F=[piece(p,k,I) for I in sets]
    for I,G in zip(sets,F):
        assert G==G[::-1] and G[0]==(1,)+(0,)*(p-2)
        assert G[1]==canon([-int(mobius(k))*int(x in I) for x in range(p)])
    for A,B in combinations(F,2):
        assert any((u+v)%2 for u,v in zip(A[1],B[1]))
    # Full product by adjoining all linear groups in succession.
    full=piece(p,k,range(1,p))
    assert full==[(a,)+(0,)*(p-2) for a in coeff(p*k)]
    unit_cases=0
    if 3 in J and k==1:
        for c in (-1,1):
            values={trace_eval(G,c) for G in F}
            assert len(values)==1
            z=values.pop()
            assert abs(z[0])==1 and not any(z[1:])
            unit_cases+=g
    if k==5 and 5 in J:
        for c in (-1,1):
            assert all(trace_eval(G,c)==(1,)+(0,)*(p-2) for G in F)
            unit_cases+=g
    return g,g*(g-1)//2,unit_cases


def signs():
    # All sign tables with four rows and four weighted places. Flip each
    # row to align at the first place, then check the averaging bound.
    n=0
    weights=[35,25,25,15]
    for T in product((1,-1),repeat=16):
        rows=[[T[i]*v for v in T[i:i+4]] for i in range(0,16,4)]
        C=[sum(w*a*b for w,a,b in zip(weights,U,V))
           for U,V in combinations(rows,2)]
        assert sum(C)>=2*(4*weights[0]-sum(weights))
        assert 3*max(C)>=4*weights[0]-sum(weights)
        n+=1
    return n


if __name__=='__main__':
    cases=[(p,k,g) for p,g in [(17,4),(17,8),(41,4)] for k in [1,2,3,5,6,10]]
    cases.append((193,1,4))
    a,b,c=map(sum,zip(*(check(*t) for t in cases)))
    print(len(cases),'products,',a,'pieces,',b,'linear coefficients of pairs')
    print(c,'trace tests,',signs(),'sign tables')
