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


def certify(p, h, ell, dim):
    m = h
    while m % 2 == 0:
        m //= 2
    assert isprime(p) and m in (5, 7)
    assert period(p) == h
    split_test(p, ell, h)
    print(f"p={p} h={h} ell={ell} split test OK. Certifying degree {m}...", flush=True)
    # Request unconditional certification, with no flag. A GP exception can
    # return process status zero, so also require one exact success message.
    script = f"""
p={p}; m={m}; ell={ell}; r={dim};
{{
  f=polsubcyclo(p,m);
  if(poldegree(f)!=m, error("degree"));
  b=bnfinit(f,1);
  if(bnfcertify(b)!=1, error("certification"));
  if(b.cyc!=vector(r,j,2), error("class invariants"));
  ideals=idealprimedec(b,ell);
  if(#ideals!=m, error("splitting"));
  columns=Mat(vector(m,j,bnfisprincipal(b,ideals[j],0)));
  if(matrank(columns*Mod(1,2))!=r, error("insufficient rank"));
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
