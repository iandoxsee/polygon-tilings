# Divisor-level signs and a reflection identity

**Compiled arithmetic results.** These lemmas compare real sign sums at different moduli. They do not establish that all proper prefixes can be detected, or that any Lucas term has a new prime.

Write $|x|_d=\min(x\bmod d,d-(x\bmod d))$. For positive $d$ put
$$
 A(N,d,u,v;t)=\sum_{1\le j\le t,\ (j,N)=1} (|uj|_d-|vj|_d).
$$
The minus sign gives the same parity as the sum of the two masks. It lets us cancel a complete period over the integers.

## Changing the conductor

[DivisorLevels](DivisorLevels.lean) proves Möbius inversion for arbitrary integer weights with a coprimality restriction. [FoldedLevels](FoldedLevels.lean) specializes it to
$$
 A(dm,d,u,v;t)=\sum_{h\mid m,\ (h,d)=1}\mu(h)
 A(d,d,uh,vh;\lfloor t/h\rfloor).
$$
This holds for every positive $m$, even when $d$ and $m$ share primes. For prime $m=q$, subtract the term at $t/q$ only if $q\nmid d$. Increasing the exponent of a prime already in the coprimality restriction leaves that restriction unchanged. The modulus in the summand and cutoff must stay fixed for this observation.

Alternatively one can expand against **all** $h\mid N$ and sum over unrestricted integers $i\le t/h$. With $g=(d,h)$ the two folded values at $hi$ have common factor $g$. Removing it changes the modulus to $d/g$ and multiplies both multipliers by $h/g$. These identities include repeated primes and arbitrary cutoffs.

## Why the reference cuts simplify

Suppose $d,m$ odd and $u,v$ coprime to $d$. [SignPeriods](SignPeriods.lean) proves exact period cancellation and reflection at $d-1-t$. [ReferenceCuts](ReferenceCuts.lean) proves the half-prefix sum at $dm$ is zero. For $d>3$ and $z=3,6$, set $t=\lfloor dm/z\rfloor$. Each inner sum in the first formula becomes
$$
 \epsilon_z(m/h) A(d,d,uh,vh;\lfloor d/z\rfloor),
$$
where $\epsilon_z(n)$ is $1$ at $n\equiv1$, $-1$ at $n\equiv-1$, and zero otherwise modulo $z$. When $3\mid m/h$ the interval ends at a whole or half period. When $3\mid d$, the boundary $d/3$ at the third cut is a nonunit.

For example, at $N=33,d=11,u=1,v=3,z=3$, the $h=1$ contribution is zero. The remaining one is $-A(11,11,3,9;3)=-(1+1-3)=1$.

## Removing multiples of three

[ThreeBlocks](ThreeBlocks.lean) proves that if $f$ is an even integer-valued function of positive period $M$ coprime to three and $2b=Mr$, then
$$
 \sum_{1\le i\le 3b,\ 3\nmid i} f(i)=r\sum_{i=0}^{M-1}f(i).
$$
Reverse the second progression $3i+2$, reflect it in zero and translate by $6b$. The two progressions now form $3i+1$ for $0\le i<2b$, covering $r$ full periods. In particular if $b=2^v r$ with $r$ odd, take $M=2^{v+1}$. Odd period weight forces an odd answer.

Run [the Lean replay](verify_level_lean.sh) with Bash from this folder using the repository's Lean project. See [axiom checks](levels-lean.txt).

## Separate finite stress test

[The conductor generator](low_order.py) selects all odd squarefree $17\le N\le 3000000$ dividing some $2^k\pm1$ for $4\le k\le35$. Here powers of two have relatively few distinct actions up to sign. [The independent check](order_stress.cpp) computes folded parity at even multiplier $a$ by rounding $aj/d$ to the nearest integer and taking parity. At every divisor $d>1$ it tests the difference of the masks at $a$ and $ca$, for powers of two $a$ up to sign and $c=3,5,7$ coprime to $d$, stopping once all competing prefixes are excluded. It omits the full prefix, which duplicates the empty one. The three reference cutoffs are $0,\lfloor N/3\rfloor,\lfloor N/6\rfloor$.

Run `bash verify_level_audit.sh` with Python 3 and a C++17 compiler. The [recorded run](levels-audit.txt) found no collisions against those references on 366 conductors. This test makes no assertion about other pairs of prefixes or other conductors.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics, formalization, testing and writing.
