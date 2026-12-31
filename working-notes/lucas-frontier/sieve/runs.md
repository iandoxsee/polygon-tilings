# Consecutive indices and explicit Lucas cutoffs

**Update.** The [Lean proof map and extended table](cutoff-lean.md) give a 48-fold improvement to the explicit threshold, more coefficient families and the precise remaining formalization gap. The original bounds below remain valid.


**Proof draft.** For $U_0=0,\ U_1=1,\ U_{n+2}=PU_{n+1}-QU_n$, assume coprime nonzero integers and a nontorsion characteristic-root ratio. A witness is a prime outside $P^2-4Q$ first dividing the sequence at the given index, to odd order. Each index has its own witness. Results below depend on the cited drafts.

## Long runs for both root types

Fix a finite collection of sequences. The [density draft](../../../dominoes/lucas-density.md) and its [sharper estimate](../../../dominoes/lucas-audit.md) bound the number of indices up to $2X$ failing for at least one of them by $O(X/(\log X)^{1/1000})$. Even the original smaller positive exponent would suffice for arbitrarily long runs.

Each failure spoils at most $L$ possible starting points of a block of length $L$. For example the failure at the cross spoils just four starts when $L=4$.

~~~text
Index       1 2 3 4 5 6 7 8 9
Failure     . . . . × . . . .
Spoiled       └─────┘           starts 2, 3, 4, 5
Good block  ● ● ● ●
Good block            ● ● ● ●
~~~

Thus if $L=o((\log X)^{1/1000})$, almost every start in $[X,2X-L]$ works simultaneously for every sequence in the collection. Taking a sufficiently small constant times $(\log X)^{1/1000}$ guarantees at least one such block in every sufficiently large $[X,2X]$. The growth is very slow. Even failures at every power of two would be compatible with this counting argument. An infinite tail requires a different proof.

## Bounding the last failure using size

Now assume $P^2>4Q$ and $v_2(Q)=2$ or $3$. Let $D_0$ be the odd squarefree part of $Q/4$ for positive $Q$, or of $(Q/4)(P^2-4Q)$ for negative $Q$. Take absolute values and keep odd primes whose exponents are odd.

The [split-factor draft, §§5–6](split-four.md) gives an explicit threshold $12D_0(16\sigma(D_0))^4$, where $\sigma$ sums positive divisors. Here is an asymptotic improvement. **For every fixed $\epsilon>0$, any failure satisfies**
$$
                        n\ll_\epsilon D_0^{3+\epsilon}.
$$
The constant is independent of the sequence. Write $n=2^aN$ with $N$ odd. For $N>1$ and $n>12$, setting $J=\{p:p^2\mid N\}$, failure requires both
$$
  \varphi(N)/2^{|J|}\le16\sigma(D_0),\qquad 2^a<4ND_0.
$$
For any $\eta>0$, the left side of the first inequality is $\gg_\eta N^{1-\eta}$. Indeed the loss at $p$ is at most $2p/(p-1)\le3$, absorbed by $p^\eta$ for all sufficiently large primes. The finitely many smaller primes cost a constant regardless of exponent. Likewise $\sigma(D_0)\ll_\eta D_0^{1+\eta}$ by multiplying $1+1/p$ over its primes. Consequently
$$
 n<4N^2D_0\ll_\eta D_0^{1+2(1+\eta)/(1-\eta)}.
$$
Choose $\eta$ sufficiently small. The $N=1$ case already gives $n<36D_0$ for $n>12$. This bound uses size in two separate directions. Large odd part forces too many roots of a polynomial of bounded degree. Large power of two forces a nonconstant Fourier sum to be constant for an entire period.

## Uniform cutoffs from the unsummed test

For positive $Q$ the following conclusions of the split-factor draft and a finite calculation are uniform over **all** odd $u$ and all eligible $P$.

| $Q$ | Candidates above 12 after the two size tests | Largest candidate | Still undecided by this test | All indices covered from |
|---|---:|---:|---|---:|
| $4u^2$ | 55 | 2,880 | none | 13 |
| $8u^2$ | 68 | 5,760 | 16, 24 | 25 |
| $12u^2$ | 241 | 179,200 | none | 13 |
| $24u^2$ | 274 | 358,400 | 16, 20, 24 | 25 |

An undecided position need not be a failure. The magnitude bounds make this a finite calculation even though both the coefficients and indices range without limit.

**How to reproduce the calculation.** Run `python3 audit_runs.py` in this directory. The [checker](audit_runs.py) uses $q=Q/4$ only through its odd squarefree part and its residue modulo four. Multiplication by an odd square leaves both unchanged. Enumerate odd $N\le(16\sigma(D_0))^2$ satisfying (7) of the draft. For $N>1$ put $M=\operatorname{lcm}(N,D_0)$ and keep $2^a<2M$ for odd $q$ or $2^a<4M$ for even $q$. For $N=1$ use $M=\operatorname{lcm}(3,D_0)$ and replace 2 and 4 in those bounds by 6 and 12. These bounds include the small $a$ cases as $M\ge3$.

Keep the individual bits of (5) before the sum over lifts. Set $e=\max(4,2^a)$, and define
$$
 G(i)=\sum_{t\ {\rm primitive}\ M} t^i/(1+t^e)
$$
in characteristic two. For each allowed $l,j$ put $r=jM/N$. For each monomial $S^u$ in the reduction of $c$ in §4 take $k=e/2-l-u\bmod e$ in $[0,e)$. Add over these monomials the bits
$$
 G(k+r)+G(k+r/2)\quad (N>1),\qquad
 G(k)+G(3^{-1}k\bmod e)\quad (N=1).
$$
Halving in the first formula is modulo $M$. The first formula uses the variable change $t^2\mapsto t$ in the second binomial. Any extra constant at $k=0$ in §4 cancels between binomials. The second uses the alternate unit of (9), where $a\ge4$ and $k$ is odd. Any disagreement between values for two choices of $l,j$ excludes failure.

To compute $G(i)$ take $f=\Phi_M\bmod 2$. By Lagrange interpolation the leading coefficient at degree $\deg(f)-1$ of $X^i f'(X)/(1+X^e)\bmod f$ is the desired sum. The roots are distinct and the denominator is invertible since $M>1$ is odd. A second check (add `--cross-check`) via the Ramanujan recurrence in [the earlier audit](audit_split_four.py) agrees on all 231 distinct tables. This verifies the finite step independently of the earlier trace implementation. The arithmetic inputs of the split-factor draft still require external review and are not completely formalized.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs and computation.
