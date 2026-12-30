# Three interior gaps from a shifted comparison

**Proof draft for independent review.** Take the [returning-prime hypotheses](character-gaps.md). In the Lucas recurrence $U_{j+2}=PU_{j+1}-QU_j$, $U_0=0,U_1=1$, the nonzero coefficients are coprime, $P^2<4Q$ and $Q\equiv2\bmod4$. The odd radical of the index is $m=Mq$, with $M\ge5$ and $q$ the largest prime. The index lies outside $m,2m,4m$. Suppose a prime outside the discriminant first appearing to odd valuation at this index is missing and $q$ occurs to odd order in the homogeneous cyclotomic factor. Then $q\equiv\pm1\bmod M$ and $q>M$.

Fix $d\in\{3,4,6\}$ and put $L=|K-m/d|$ for the folded cutoff $K$. Previously the [character estimate](character-gaps.md) gave $L>q^{3/4-\varepsilon}$ for every fixed $\varepsilon>0$ with no support bound. For sufficiently large $q$ we obtain the following improvements under the indicated assumptions.

* With boundedly many distinct primes in $m$, for each fixed $C>\log 2$,
$$
                      L>q^{1-C/\log\log q}.
$$
* If in addition $M\ge q^\kappa$ for fixed $\kappa>0$,
$$
                      L>10^{-6}q\sqrt M\ge10^{-6}m^{3/4}.
$$

In particular $L>10^{-6}m^{3/4}$ holds with bounded support alone. For $M<q^{1/4}$ use the first estimate since $m^{3/4}<q^{15/16}$, and otherwise the second with $\kappa=1/4$. These are necessary conditions, uniform in the index exponents. They leave the space between the gaps open. The comparison with $m^{3/4}$ uses $q>M$.

**Idea.** The old argument stayed in the identity residue class and needed a change of quadratic character. Move to any other class modulo sign. The parity must now stay fixed there. Even when a single class supplies too few samples, we can compare two multipliers from the same class. A large integer shift suffices at distances of order $q$. Farther away a rational multiplier makes the comparison stable while we vary the numerator.

![Two multipliers on the same short interval, with different numbers of boundary crossings](shifted-centers.svg)

## 1. One moving boundary

Let $F(j)=[|j|_m\le K]$ on units modulo sign, let $T(j)=[|j|_m<m/d]$ and let $W$ be the symmetric difference. The bit
$$
                     B(s)=\sum_{j\in W} F(sj)\pmod2
$$
is the same at any two units $s,s'$ agreeing modulo $M$ outside $\pm1$. Indeed the contribution from $F$ is constant by the [inertia law](inertia-overlap.md). For $T$ use the [unit ratio](character-gaps.md#2-near-one-third-one-quarter-or-one-sixth) at the two inverse multipliers. Its reduction is one since the reduced root has order $M$, and its two signatures have equal total weight. The same reciprocity proof thus works for this pair.

Suppose a bound fails on an unbounded sequence. In either case $K/m\to1/d$. We can assume $L>q^{2/3}$ by the old estimate. Write
$$
 g=(m,d),\quad h=d/g,\quad c=m/d,\quad
 \sigma=\operatorname{sgn}(K-c),\quad D=hL-[\sigma=-1].
$$
By the [short-list calculation](third-cutoff.md#2-a-short-difference-without-dividing-by-three), $W$ consists exactly of $j=c+\sigma b/h$ for
$$
 1\le b\le D,\quad (b,m/g)=1,\quad
 b\bmod d\in\{\sigma(hv-m/g)\bmod d:(v,g)=1\}.
$$
The subtraction in $D$ excludes $j=K$ when $K<c$. No unit sits at $c$.

For $s\equiv-1\bmod d$, a hit occurs exactly when $sb$ is in one of the intervals
$$
   [A+ihm-hK,A+ihm+hK],\qquad i\ge0,
   \qquad A=\begin{cases}hc&\sigma=1,\\h(m-c)&\sigma=-1.\end{cases}
$$
Set $X=h(K+c)$ in the first case and $X=h(m-c-K)$ in the second. Put $N=X/D\asymp m/L$. For $1.1N<s<1.3N$, only one boundary is crossed. In the first case hits are $b\le X/s$. In the second case misses are $b<X/s$. Indeed, in the limit $1.3(2/d)<1$ and $1.3(1-2/d)<1$ for all three denominators. The strict and weak conventions make no difference to the estimates.

## 2. When one class suffices

Take $s\equiv2\bmod M$, $s\equiv-1\bmod d$. These are compatible even when $3\mid M$. The class is outside $\pm1$ since $M\ge5$. Write $s=H(j+\theta)$ where $H=\operatorname{lcm}(M,d)$ and $0\le\theta<1$. Deleting multiples of $q$ costs a vanishing proportion since $q\nmid H$. The sampling scale $T_0=N/H\asymp q/L$ exceeds $\exp(C_0\log q/\log\log q)$ eventually, with $\log 2<C_0<C$.

Apply inclusion-exclusion over growing prime factors of $m/g$ after passing to a subsequence where each prime is fixed or tends to infinity. Retain the fixed factors in the periodic counting function. Thus the count parity is a sum of boundedly many periodic bits evaluated at $X/(eH(j+\theta))$ for products $e$ of the growing factors, including $1$. A common period is twice $d$ times the fixed product. The main bit takes both values on open intervals since the allowed classes contain an integer coprime to the fixed product by CRT. The fixed product is coprime to $d$.

Pass to limits of $D/e$. Bounded scales give constant bits on a smaller fixed open subinterval of $j/T_0$ away from jumps. Every growing coordinate is individually uniform modulo the common period. The main one is independent of all the others in every joint limit, since each fixed Fourier combination using it has numerator asymptotic to a nonzero constant times $X/H\asymp q$. These statements follow from [fixed-order differencing](power-gap.md#reciprocal-phases) if $T_0$ is at least a fixed power of $q$, and the [growing-order single-phase estimate](adjacent-counts.md#2-a-two-phase-estimate) if $T_0=q^{o(1)}$, after subselection. The shift $\theta$ replaces the normalized coordinate $x$ by $x+\theta/T_0$, staying in a fixed compact interval in $(0,\infty)$ in every derivative estimate. Marginal uniformity gives zero limiting mass at jumps. Hence both parities occur, contradicting constancy.


## 3. When a single class is too short

Suppose now $L\le10^{-6}q\sqrt M$ and $M\ge q^\kappa$ for fixed $\kappa>0$. By §2, $L\ge q^{1-o(1)}$. Thus
$$
                   10^5\sqrt M<N\ll M q^{o(1)}
$$
since $X/(hm)>1/4$ eventually and $D\le hL$. Use all $s\equiv-1\bmod d$ in §1, prescribing a class avoiding $0,-d$ at each fixed prime of $M$ outside $d$. This is possible since the primes are odd. Deleting boundedly many forbidden residue classes per growing prime costs $o(N)$ points. In particular require $s$ and $s+d$ to be units outside $\pm1\bmod M$.

We use the [shifted differencing argument](three-inversions.md#4-the-last-phase-cannot-be-cancelled). A phase of magnitude $V\to\infty$, at most a fixed power of $N$, gives cancellation on the progression and fixed subintervals when the phase divided by $V$ converges with every fixed derivative in $z=s/N$ to a nonpolynomial rational function without poles on the interval. Indeed choose derivative order $l$ larger than twice the growth exponent plus four. Remove arbitrarily short neighborhoods of the finitely many zeros of that derivative of the limit. On the remaining intervals the derivative is bounded above and bounded away from zero in magnitude. The [ordinary differencing proof](moving-lifts.md#5-why-a-growing-number-of-corrections-is-harmless-here) with progression scale proportional to $N$ and shifts up to a constant times $NV^{-1/l}$ gives cancellation even when $V$ grows slowly. We use this as our Fourier test.

**First suppose $L/q$ stays bounded.** Take $H=dM\lceil N/(dM)\rceil$. Then $H/N$ tends after subselection to a finite $h_0\ge1$. Compare $s$ and $s+H$, deleting the additional $o(N)$ failures of coprimality. We must have $B(s)=B(s+H)$.

The shifted list has boundedly many windows in §1 since $(s+H)D=O(m)$. Each contributes the difference of two counts at endpoints divided by $s+H$, truncated to $[1,D]$. Pass to a smaller fixed open interval of $s/N$ fixing all truncation decisions by taking limits of the finitely many change points. Constant bits may be fixed by subselection. Expand both sides as in §2. Bounded scales are constant on a further subinterval after taking limits. Each growing coordinate is individually uniform modulo its fixed period.

The leading unshifted coordinate $X/s$ is independent of every other growing coordinate jointly in each limiting distribution. Indeed, any Fourier combination using it has form
$$
                 A_1/s+A_2/(s+H),
 \qquad A_1/X\to a\ne0,\qquad A_2/X\to b
$$
after further subselection. The other unshifted terms have numerators $o(X)$. The limiting phase after division by $X/N$ is $a/z+b/(z+h_0)$, with an uncancelled pole at zero. The Fourier test applies. Since the unshifted main bit takes both values on open intervals, equality of the two parities cannot persist. Marginal uniformity makes all jump sets null.

## 4. Rational multipliers when $L/q\to\infty$

Now $N=o(M)$ and $M/N^2<10^{-10}$. Set $b=\lceil M/s\rceil$. Restrict to
$$
          \lambda<b-M/s<2\lambda,\qquad \lambda=1/10000 .
$$
Prescribe $b\equiv0\bmod d$ when $(d,M)=1$ and $b\equiv1\bmod d$ otherwise. Require $b\equiv1$ at fixed primes of $M$ outside $d$. These conditions on $b$ and its fractional displacement select a fixed open interval modulo a fixed period for $M/s$. Also insist on $(b,m)=1$. Indeed $b\asymp M/N\to\infty$ and each value occurs $O(1+N^2/M)$ times by solving for $s$. Multiples of each growing prime thus cost $o(N)$ points.

Use the **same** $b$ for $v=s$ and $s+d$, and put $a_v=bv-M$. We have $0<a_v\le4\lambda N$ eventually since $b\le M/N+1$. Each $a_v$ is a unit at $M$ and smaller than $q$. Thus $v$ and $a_v/b$ agree modulo $M$ and
$$
                           B(v)=B(a_v/b).
$$
For $j=c+\sigma y/h$ on the §1 list, choose $k\bmod b$ so $b\mid a_v j+km$. This class is independent of $v$ since $a_v\equiv-M\bmod b$. The hit at $a_v/b$ is exactly
$$
              \left|a_v/d+k+\sigma a_v y/(hm)\right|_b\le bK/m ,
$$
with distance to a multiple of $b$. Changing $v$ by $d$ adds $b$ to $a_v/d$. The grid distance before perturbation either equals $b/d$ or differs by at least $1/d$. The error in the threshold is $bL/m\le 2b/N$ eventually, since $L/m=(D+O(1))/(hm)$ and $D=X/N$. The displacement is at most $4\lambda X/(hm)\le4\lambda$. Thus every nontie is stable.

A tie requires $a_v\equiv\pm b\bmod d$. If $(M,d)=1$ the choice $b\equiv0\bmod d$ precludes this. Otherwise $3\mid M,d$ and $a_v\equiv-b\bmod3$ with $3\nmid b$. Only the negative tie is possible. At $-b/d$ modulo $b$ the positive displacement when $\sigma=1$ moves inward and the cutoff is above $b/d$. For $\sigma=-1$ it moves outward and the cutoff is below $b/d$. Thus the two rational multipliers give identical bits. We conclude $B(s)=B(s+d)$.

### Why consecutive counts cannot agree

Expand as in §2. In addition to the growing coordinates $X/(es)$ and $X/(e(s+d))$, retain $M/s$ modulo the fixed period selecting $b$. This coordinate is uniform since $M/N\to\infty$. The two coordinates with $e=1$ are jointly uniform and independent of all the others, including the selection coordinate. Indeed a Fourier combination involving them has form
$$
                   A/s+B/(s+d),\quad
              A/X\to a,\quad B/X\to b',\quad (a,b')\ne(0,0).
$$
The nonzero limits come from the main frequencies since $M=o(X)$ and every growing-prime deletion has numerator $o(X)$. Rewrite the phase as
$$
            \frac{(A+B)/N}{z}-\frac{dB/N^2}{z(z+d/N)} .
$$
If $a+b'\ne0$ the first coefficient grows. Otherwise $b'\ne0$ and $X/N^2\gg(q/M)(M/N)^2\to\infty$, so the second coefficient grows. Divide by the larger absolute coefficient. A subsequential limit with all fixed derivatives is $a_1/z+b_1/z^2$ with at least one coefficient of magnitude one. Thus the Fourier test applies even when some unshifted deletions are as large as the second-order term. Every coordinate has polynomially bounded scale since $N>q^{\kappa/2}$.

The selection interval has positive limiting probability. Conditional on it, the two main bits are independent, each taking both values with positive probability, and independent of the other bits. Consequently the parities disagree on a positive proportion of the progression. The discarded $o(N)$ points do not remove this contradiction.

The [finite audit](audit_shifted_centers.py) checks the list and crossing formulas, including $3\mid M$, and the stability of the rational comparison. It does not verify the asymptotic argument. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics and verification.
