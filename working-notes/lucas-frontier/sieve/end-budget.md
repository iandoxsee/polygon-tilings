# A gap at both ends proportional to the radical

**Proof draft.** Use the sequence, nondegeneracy and witness assumptions of [the sign test](spacing.md). Here mixed support means at least two distinct prime factors. For clarity the cutoff $0\le K<N/2$ is any integer such that the negative signs of $P^2-2Q-sQ\eta_j$ on folded units $1\le j<N/2$ form the prefix through $K$ or its complement, where $s=1$ at $N$ and $s=-1$ at $2N$ and $\eta_j=2\cos(2\pi j/N)$. Such a prefix exists by monotonicity.

Take odd nonsquarefree $N$ with mixed support, $m=\operatorname{rad}N$, $L=N/m>1$, $k=\omega(m)$, $T=2\cdot25^k$, $m>10T$. For $Q\equiv2\bmod4$ consider the sign cutoff $K$ at $N$ or $2N$ as in spacing.md. **At a failure without an odd returning valuation,**
$$
             \min(K,N-2K)\ge m/(10T).
$$
Thus both distances are $m^{1-o(1)}$ or greater, and linear in the radical for bounded prime count, uniformly in coefficients. The distances are on the original grid, without folding to the radical. This leaves the middle and odd returns open.

For every nonzero multiplier $a\bmod N$, not necessarily a unit, put
$$
 A(a)=\sum_{1\le j\le K,(j,N)=1}W_N(aj),\qquad
 D(a)=\sum_{d\mid m,(a,Ld)=1} W_{Ld}(a^{-1}).
$$
Here $W_h$ gives the parity of the least absolute residue. Then $A=D$ by spacing.md §§3,5, pairing directly with the single unit $\eta_{a/2}$ rather than with a quotient. This is permitted by the absence of any odd valuation, and every such unit has positive norm. Full lists contribute zero, so we may complement the prefix. In particular $D(a)=0$ if $a$ shares a prime with $L$. Also $D(1)=D(2)=0$ by mixed support: the latter sum is $\sum_{d\mid m}(Ld-1)/2$ modulo two, zero by additivity modulo two of $(v-1)/2$ on odd products.

Write $C(v)$ for the parity of the number of positive integers through $v$ coprime to $m$, for integer $v\ge0$. For a positive unit $s$ modulo $N$,
$$
 D(1/s)=\sum_{d\mid m}\lfloor s/(Ld)+1/2\rfloor.
$$
Indeed the linear terms $s$ cancel. For odd $s$ we also have
$$
 D(2/s)=\sum_{d\mid m}\lfloor s/(2Ld)\rfloor
$$
modulo two: the centered lift is $(s-Ld)/2-Ld\lfloor s/(2Ld)\rfloor$, and the first terms cancel as for $D(2)$.

### Lower end

Suppose $K<m/(10T)$. Whenever $1\le t\le T+1$ and $s=Lt-1$ is a unit, take $a=1/s$, $a+1=Lt/s$. For $j\le K$ write $aj/N=cj/s+j/(sN)$ with $as=1+cN$. The two arguments $aj/N$ and $(a+1)j/N$ are immediately above the same rational $cj/s$, within $1/(2s)$, since $2(s+1)K<N$. They therefore have equal nearest-integer floors even if the rational is a half-integer. Hence $A(a)+A(a+1)=A(1)$, since $W_N(x)\equiv x+\lfloor x/N+1/2\rfloor$. The second slope shares a prime with $L$ and is nonzero. Consequently
$$
 0=D(a)=\sum_{d\mid m}\lfloor t/d+1/2\rfloor=C(2t)+C(t).
$$
The small perturbation $-1/(Ld)$ cannot change a floor since $d$ is odd and $L\ge3$. The final equality follows by inclusion-exclusion.

Choose $1\le t\le T$ with $Lt-1,L(t+1)-1,2t+1$ all units. This is possible by the sieve below. Subtract the last display for $t$ and $t+1$. The contributions of $2t+2$ and $t+1$ agree, leaving one, impossible.

### Upper end

Suppose $N-2K<m/(10T)$. Complement the list and write $j=(N-y)/2$ with $y$ positive odd and $y<N-2K$. For $as=e+cN$ where $e=1,2$, compare $a$ and $a+2$. Modulo one their arguments are
$$
 a/2-cy/(2s)-ey/(2sN),\qquad
 a/2-cy/(2s)-(e+2s)y/(2sN).
$$
When $(e+2s)y<N$ these are immediately below the same multiple of $1/(2s)$, with no half-integer crossing. Taking the lifts $aj$ and $aj-y$ therefore gives $W_N(aj)+W_N((a+2)j)=y\bmod2=W_N(2j)$. Thus if $a+2$ shares a prime with $L$ and is nonzero, $D(a)=D(2)=0$.

Two choices give the following rules for unit denominators.
* At $1\le t\le 2T+1$, put $s=2Lt-1$, $e=2$. Then $a+2=4Lt/s$ and $0=D(a)=C(t-1)$.
* At $1\le u\le T$, put $s=((2u+1)L-1)/2$, $e=1$. Then $a+2=(2u+1)L/s$ and $0=D(a)=C(2u)+C(u)$, since the nearest-integer floors are $\lfloor u/d+1/2\rfloor$.

Both satisfy the crossing bound since $e+2s\le 4L(2T+1)$. If $3\mid m$ and $L\equiv-1\bmod3$, choose $t\le T$ with $t,2Lt-1,2L(t+1)-1$ units. The first rule at $t,t+1$ contradicts coprimality of $t$. Otherwise choose $u\le T$ with
$$
 u,\quad 2Lu-1,\quad 2L(2u+1)-1,\quad L(2u+1)-1
$$
units. The first rule at $t=u,2u+1$ yields $C(u-1)=C(2u)=0$. The second gives $C(u)=0$, impossible.

### The sieve

Each request forbids at most four residues at each prime of $m$, and never a whole prime. At three the lower request permits a choice by direct substitution: $t=2$ if $L\equiv1$, and $t=0$ otherwise. In the special upper request $t=2$ works, and in the other upper request $u=1$ works if three occurs. Thus local density is at least $1/5$ everywhere. Inclusion-exclusion on $[1,T]$ gives at least $T/5^k-5^k>0$ surviving integers. Only the support matters, and no list of individual primes is checked.

Run [the finite check](audit_end_budget.py) with Python and SymPy. It checks 2,689,852 crossing identities and the auxiliary floor evaluations on its sample. The bound comes from the argument above.

Ian Doxsee used Astra 6.3 extensively. This is a paper argument conditional on the local pairing in spacing.md.
