# Descending through the divisors of a cutoff

**Proof draft for review.** When the largest index prime $q$ is smaller than the product $M$ of the others, many endpoints can coincide. We show how to finish if each interval separately gives a constant. The key observation is that two different prime divisors cannot both put their shorter intervals exactly halfway around the circle.

Take nonzero coprime integers $P,Q$ with $Q\equiv2\bmod4$, and write $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness is a prime away from the discriminant first dividing $U$ at the specified index and occurring there to odd order. Take $N$ odd with at least three distinct prime factors. Put $m=\operatorname{rad} N=Mq$ with $q$ the largest prime and $L=2^{\omega(M)}$. Write $e$ for the odd part of $q-1$.

**Three primes.** If $L=4$, each of $N,2N$ has a witness for all positive exponents provided

* $q>4096$,
* the sixteen residues $\pm d,\pm 2d$ for $d\mid M$ are distinct modulo $q$,
* either some power of two equals $-1$ modulo $e$ (allow $e=1$), or the [period test](sparse-steps.md#4-varying-the-number-of-differences) holds, e.g. $(q-1)/t\ge2048$.

For example take $N=65003^a65011^b65537^c$. Here $e=1$, and the four steps modulo $65537$ are $1,-534,-526,18736$. The result also allows primes of very different sizes.

![Two incompatible ranges at the first descent step.](endpoint-descent.svg)

## 1. The endpoint lemma

Write $h=(q-1)/2$. Suppose $0\le K\le(m-1)/2$ and for every divisor $d\mid M$ we have
$$
 r_d=\lfloor K/d\rfloor\bmod q\ \in\{0,h,q-1\},
 \qquad \#\{d:r_d=h\}\ \text{even}.
$$
Then $K=0$ or $(m-1)/2$.

Start at $d=M$. We have either $K<M$ or $K\ge Mh$. In the latter case $J=m-1-2K$ satisfies $0\le J<M$. If $J<d$ and $p\mid d$ is prime, write $c=d/p$. The integer $\lfloor K/c\rfloor$ is at most $(m/c-1)/2$ and falls short of this by
$$
 \left\lceil\frac{J+1-c}{2c}\right\rceil \in[0,(p-1)/2].
$$
The upper endpoint is strictly below $h$, and $(m/c-1)/2$ has residue $h$. The only allowed shortfall is zero, giving $J<c$. Descend to $c=1$ to obtain $J=0$.

Now suppose $K<d$ for a composite divisor $d$ of $M$, initially $M$. For each prime $p\mid d$ the length $\lfloor K/(d/p)\rfloor$ is below $p\le q-2$, so is zero or $h$. If it is $h$ for one prime then $K/d\ge h/p>1/3$. It must therefore be $h$ for every prime dividing $d$, since zero would require $K/d<1/3$ or smaller. But for two such primes $p<r$ this requires
$$
 h/p\le K/d<(h+1)/r,
$$
which is impossible since $(r-p)h\ge q-1>p$. Hence $K<d/p$ for all of them. Descending gives $K<d$ for every $d>1$ dividing $M$. Only $d=1$ could give $h$, ruled out by even parity. Since $K$ is smaller than every prime factor of $M$, this gives $K=0$. For prime $M$ the last argument applies directly.

## 2. Why the intervals separate

Work with complex roots and nonsquarefree $N$, using [Granville, Theorem 3](https://arxiv.org/abs/1212.6306) for real roots and [the squarefree result](squarefree-complete.md) otherwise. Assume a witness is missing. We give the more general argument for arbitrary $L$, assuming the $4L$ residues above are distinct and $q>(2L)^L$.

Write $K$ for the folded cutoff in [the sign calculation](sign-fibers.md#2-two-lists-of-endpoints). Under either sign hypothesis above, with the period test taken for the actual $M$, the projected prefix $F$ is constant off zero. For the first use [the quadratic extension](sign-extension.md#3-how-the-two-signs-are-recovered). For the second, §4 of the period argument only uses $M<q$ **after** deriving constancy. The constant is zero and the returning valuation is even by the lower unit and return arguments in [the sign calculation](sign-fibers.md), which do not need $M<q$. In particular a return would itself imply $q\ge8M-1$.

Apply [the rotation argument, §2](small-rotation.md#2-separating-the-rotations) with the trivial subgroup $s=1$ to this constant sum. Here we start directly at its equation (2), with the folded cutoff. All exponents are lifted over the ordinary integers. Each difference row has squared length at most $4L$, and a minor of size $j$ is divisible by $2^{\max(0,j-L)}$ by the same paired columns. Its absolute value after division is at most $(2L)^L<q$. Thus the lift and the pole argument apply, using the distinctness condition. They give a constant for each individual fraction. No size comparison with $M$ enters.

By Fourier inversion off zero as in that argument, each centered interval with step $d$ and radius $\lfloor K/d\rfloor$ counts each nonzero residue with the same parity. Removing $q$ from a radius removes two complete periods. For remaining radius $r_d$ the parity off zero is the indicator of the opposite pairs through $\min(r_d,q-1-r_d)$ in the step coordinate. It is constant exactly for the three residues in §1 and equals one only for $h$. Since $F=0$ off zero, the parity hypothesis follows.

Thus even for general $L$ the cutoff is forced to an end or midpoint. The same conclusion holds with the rotated steps and the bound of [the several-prime rotation criterion](small-rotation.md) in place of the separation and sign assumptions. Indeed that proof gives the individual constants before using $q>M$. This is an intermediate conclusion for larger supports.

For three primes, if all repeat use [the square exclusion](squareful.md). Otherwise the [inverse-slope argument](reflection-bound.md) applies to the signed square and the endpoint conclusion. At most two primes occur once, so the larger singleton or sole singleton dominates the remaining singletons. If it is at least seven, §3 there finishes. Otherwise $q$ repeats and the totient of the product of the repeated primes is at least $q-1>15$, larger than the product of the singletons, contradicting §2 there.

[Small checks](audit_endpoint_descent.py) test §1 and the illustrated steps. This proof depends on the linked drafts. No end-to-end Lean verification or priority claim is asserted. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and checks.
