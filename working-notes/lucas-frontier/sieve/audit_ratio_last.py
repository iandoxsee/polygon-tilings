"""Unconditional split-prime certificates for the five remaining conductors.

Requires Python 3.9+, SymPy, audit_annihilator.py, and PARI/GP 2.17.2.
Set GP to a custom GP executable path if needed.
"""
import os
import subprocess

from audit_annihilator import period, split_test
from sympy import isprime, primitive_root, n_order, Matrix

CASES = [
    # conductor, period, split prime, expected class-group dimension
    (491, 7, 983, 3),
    (827, 7, 8269, 3),
    (941, 10, 5647, 4),
    (2161, 5, 12967, 4),
    (2927, 7, 23417, 3),
]


def period_product(p, m):
    """In a period basis compute Norm(1-zeta_p) and rewrite in one generator."""
    a = primitive_root(p)
    cosets = [{pow(a, k, p) for k in range(i, p-1, m)} for i in range(m)]
    # In row j, theta_0 theta_j as a linear combination of all periods.
    def row(C):
        def count(t):
            return sum((t-u) % p in C for u in cosets[0])
        return [count(next(iter(D))) - count(0) for D in cosets]

    M = Matrix([row(C) for C in cosets])
    one = Matrix([[-1]*m])
    powers = Matrix.vstack(*[one*M**j for j in range(m)])
    coeff = [1] + [0]*(p-1)
    for u in cosets[0]:
        coeff = [x - coeff[(j-u) % p] for j,x in enumerate(coeff)]
    assert all(len({coeff[i] for i in C}) == 1 for C in cosets)
    pi = Matrix([[coeff[next(iter(C))] - coeff[0] for C in cosets]])
    y = pi * powers.inv()
    assert y * powers == pi
    f = str(M.charpoly().as_expr()).replace('lambda', 'x').replace('**', '^')
    return f, '+'.join(f'({q})*x^{j}' for j, q in enumerate(y))


def certify(p, h, ell, dim):
    m = h
    while m % 2 == 0:
        m //= 2
    assert isprime(p) and m in (5, 7) and n_order(2,m) == dim
    assert period(p) == h
    split_test(p, ell, h)
    f, pi = period_product(p, m)
    # The bnf routines propose elements and relations. All are checked by
    # exact arithmetic below. No class-group or unit-group output is assumed.
    script = f"""
default(realprecision,180)
p={p}; m={m}; ell={ell}; d={dim};
{{
  f={f};
  if(!polisirreducible(f) || poldegree(f)!=m, error("field"));
  b=bnfinit(f,1);
  U=b.fu;
  if(#U!=m-1, error("units"));
  for(j=1,m-1,if(idealhnf(b,U[j])!=matid(m), error("not a unit")));
  ideals=idealprimedec(b,ell);
  if(#ideals!=m, error("splitting"));
  Z=idealpow(b,ideals[1],2);
  t=nfbasistoalg(b,bnfisprincipal(b,Z,3)[2]);
  if(idealhnf(b,t)!=Z, error("wrong generator"));
  pi0=Mod({pi},f);
  if(norm(pi0)!=p, error("norm"));
  G=select(u->Mod(u,f)!=Mod(x,f),nfgaloisconj(b));
  if(#G!=m-1 || #Set(G)!=m-1, error("automorphisms"));
  for(j=1,m-1,if(subst(f,x,Mod(G[j],f))!=0, error("not a conjugate")));
  V=vector(m-1,j,subst(lift(pi0),x,Mod(G[j],f))/pi0);
  B=Mat(vector(m-1,j,bnfisunit(b,V[j])));
  if(abs(matdet(B[1..m-1,]))!=2^(m-1+d),error("index"));
  for(j=1,m-1,if(prod(i=1,m-1,U[i]^B[i,j])*(-1)^B[m,j]!=V[j],error("wrong unit relation")));
  A=concat(U,[Mod(-1,f),t]);
  W=matrix(m+1,0);
  forprime(r=3,500,
    if(r==p || r==ell,next());
    Q=idealprimedec(b,r);
    if(#Q==m,
      for(j=1,m,
        H=nfmodprinit(b,Q[j]);
        W=matconcat([W,vector(m+1,i,1-issquare(nfmodpr(b,A[i],H)))~])
      )
    );
    if(matrank(W*Mod(1,2))==m+1,break())
  );
  if(matrank(W*Mod(1,2))!=m+1,error("residue rank"));
  print("verified")
}}
"""

    result = subprocess.run(
        [os.environ.get("GP", "gp"), "-q", "-f", "-s", "100000000"],
        input=script, text=True, capture_output=True, check=True,
    )
    if result.stderr or result.stdout.strip() != "verified":
        raise RuntimeError((result.stdout, result.stderr))
    print(f"p={p} 2-primary class group (Z/2)^{dim}, rank {dim} verified.", flush=True)


if __name__ == "__main__":
    for case in CASES:
        certify(*case)
    print("Verified the last five conductors.")
