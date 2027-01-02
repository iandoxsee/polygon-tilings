# A simultaneous square obstruction from four choices of signs

[Counting argument](joint32.md) · [Earlier two-sign method](pade-split.md) · [Lean arithmetic](Four32.lean) · [Real recovery](audit32.md)

There is an obstruction to **both** squares holding for one pair. It works without assumptions on the number or sizes of the prime factors of the index. Its main limitations are the coefficient threshold and the requirement of untwisted squares.

## A Lucas consequence

Let $n>30$, $d=\varphi(n)/2$ even, $P>0$ and $Q=bq^2$ with $q>0$ and $b$ positive squarefree satisfying [test 2](blocks31.md). Use admissible coefficients with $P>2\sqrt Q$ and correction $g=1$. Let $R=\lceil 2\sqrt b\rceil$. For any integer $s\ge5$ put
$$
 L=sd,\qquad J=(4s-4)d,\qquad K=(16R)^{6s+3},\qquad
 \theta=L/J=\frac{s}{4s-4}.
$$

**If the odd-multiplicity rule fails**, then except for a computable list of at most $4d$ rational ratios $q/P$, one must have
$$
 q\ge P^{1-\theta}/K,\qquad
 q/\gcd(q,4)=u_0u_1u_2u_3
$$
with pairwise coprime positive integers satisfying
$$
 u_0\le KqP^{\theta-1},\qquad
 \frac{P^{1-3\theta}}{4K^3}\le u_i\le KP^\theta \quad (1\le i\le3).
$$
The list is computed from the two polynomials and $s$ alone. **There is no list to check at $P>K^{4J}$.** These constants are conservative and very large.

For example $s=10$ gives $\theta=5/18$. Above threshold a witness is forced whenever $q<P^{13/18}/K$, or when $q/\gcd(q,4)$ cannot supply three disjoint factors each at least $P^{1/6}/(4K^3)$. For fixed $b$, the first exponent approaches $3/4$ as $s$ grows. A single square condition gives the analogous exponent approaching $1/2$ in the same coordinates. In particular this comparison concerns the exponent on the **same denominator** $q$, not $Q$. Larger $s$ worsens the constants.

Indeed [the two rational orbits](joint32.md#step-1-split-into-low-degree-conditions-with-controlled-reduction) give monic integral forms $P^d f(q/P),P^d h(q/P)$ with $f(0)=h(0)=1$. The two polynomials have disjoint simple zeros and are products of $d$ factors $1-\lambda T$, $|\lambda|\le R$. Both values are positive. No prime divides both, since the last layer is coprime to $2n$ for $g=1$ and at every other prime the zeros are disjoint. Thus both would have to be squares. The following argument uses this simultaneous requirement.

## A general lemma and its proof

Take any two integral polynomials $f,h$ with the properties above, both of positive even degree $d$. Let $a,B$ be coprime positive integers, $M=\max(a,B)$, and suppose $x^2=B^d f(a/B)$ and $y^2=B^d h(a/B)$ for integers $x,y$. The conclusions hold with $q,P$ replaced by $a,M$ in the bounds, and with the exceptional list in $a/B$.

Write $S=\sqrt f$, $T=\sqrt h$ for the power series with constant term one. Put $k=d/2$. Find integral polynomials $V_0,\ldots,V_3$ of respective degrees at most $L,L-k,L-k,L-d$, not all zero, such that
$$
 U=V_0+V_1S+V_2T+V_3ST=O(X^J).
$$
There are $N=4L-2d+4$ unknowns and $J$ equations. Each series coefficient of degree $j$ has denominator dividing $4^j$, by the binomial series including for $\sqrt{fh}$. On $|X|=1/(2R)$ the series have modulus at most $2^d$. Thus multiplying the equations by $4^J$ gives entries at most $D=(16R)^{2J}$ by Cauchy's estimate. With $H_0=(16R)^{6sJ}$ we have $H_0^{N-J}>(2ND)^J$ since $N-J\ge2d$ and $2N\le(16R)^J$. The $(H_0+1)^N$ vectors with entries from zero to $H_0$ have at most $(2NDH_0)^J$ images. Subtract two giving the same image. A deterministic choice can use the first collision in lexicographic order. The bound applies to any nonzero solution of this size.

Form the norm $W$ by multiplying the four sign conjugates of $U$. This is a **nonzero** integral polynomial since $f,h,fh$ are all nonsquares over $\mathbb C(X)$ by their simple disjoint zeros. The independent square roots give a field of degree four. The degree is at most $4L$ by the degree choices, and $X^J$ divides $W$. Its coefficient sum in absolute value is at most
$$
 (N H_0 (1+R)^d)^4 \le K^{4J}.
$$
For this estimate expand the product, discard terms with odd radical powers which cancel, and use the coefficient norms of $f,h$. Strip off the power of $X$. The remaining polynomial has degree at most $4L-J=4d$. Its nonzero rational roots form the exceptional list. Their reduced numerators and denominators are at most $K^{4J}$ by the rational root theorem. This explains both qualifications on the theorem. In particular there is no inference of nonvanishing merely from a formal series not being identically zero.

Outside the list all four integers
$$
 Z_{\pm,\pm}= B^L\left(V_0+V_1\frac{\pm x}{B^k}
       +V_2\frac{\pm y}{B^k}
       +V_3\frac{(\pm x)(\pm y)}{B^d}\right)(a/B)
$$
are nonzero. Here the signs in the product are the corresponding two signs, and evaluation acts on the $V_i$. By homogeneity each is bounded in absolute value by $N H_0(1+R)^d M^L$. **One** of them, denoted $Z_0$, also satisfies
$$
 |Z_0|\le K^J M^L (a/M)^J.
$$
Indeed if $a/M\le1/(4R)$ then $B=M$ and we choose the signs of the analytic roots at $a/B$. The bound on the circle and Cauchy's estimate give at most $2NH_0\,2^d(2R)^J M^L(a/M)^J$. Otherwise the ordinary bound suffices after absorbing $(4R)^J$. Since $|Z_0|\ge1$, this already proves the first inequality on $a$.

At each $p^e\parallel a$ take $e'=e$ for odd primes and $e'=e-2$ for 2. Ignore $e'\le0$. Both series converge at $a/B$ over $\mathbb Q_p$ by the denominator estimate. Their values must be some simultaneous choice of $\pm x/B^k,\pm y/B^k$. Assign $p^{e'}$ to that one sign pair. For its integer $Z_i$ all coefficients of degrees below $J$ cancel, so $p^{Je'}\mid Z_i$. Taking products gives pairwise coprime $u_i$ with product $a/\gcd(a,4)$ and $u_i^J\mid Z_i$. The four upper bounds follow. For $i\ne0$ multiply the other three upper bounds and use $a\le4\prod_i u_i$ to get $4K^3 u_i M^{3\theta}\ge M$. This proves the obstruction.

[Four32.lean](Four32.lean) checks the norm identity, the last integer-power bound and the contradiction from the small real branch, given the bounds and coverage. The series, choice of polynomials, disjoint orbits and local assignments remain paper arguments.

## Beyond a quadratic splitting

For comparison the same method with just $1,\sqrt f$ works for a polynomial of **any** degree $d$ with simple zeros and the same coefficient conditions when $B^d f(a/B)$ is square and $B^d$ is square. Allow $a$ negative by using its absolute value in all bounds. Use degrees $L,L-\lceil d/2\rceil$ and $J=(2s-2)d$. There are $2L-\lceil d/2\rceil+2$ unknowns, so the same collision and tail bounds hold with the same $K$. The evaluations are integers because $B^L/\sqrt{B^d}$ times the second polynomial at $a/B$ clears all its denominators. The norm now has degree at most $2L$, giving at most $2d$ exceptional ratios and threshold $K^{2J}$. Thus $|a|\ge M^{1-L/J}/K$ outside the list.

Apply this to every real-root pair with $g=1$, taking $B=P^2$, $a=Q$, $f(X)=\prod_i(1-s_i X)$ where $s_i$ are the conjugates of $2+\zeta_n+\zeta_n^{-1}$, $R=4$. The last layer is positive. This gives $|Q|\ge |P|^{(s-2)/(s-1)}/K$ at a failure outside the list, for all indices above 30. In the split setting with even $d$ and a prime correction, at least one of the two positive factors has even valuations everywhere, since a primitive prime is confined to one factor and the correction occurs once. Apply the one-root argument to that factor with $B=P$, $a=q$. This weaker conclusion does not require knowing which factor receives the correction.

## Why this leaves a genuine gap

At comparable heights the four coprime parts can all be near the fourth root of $M$. The inequalities then allow both squares. The [local construction](joint32.md#barrier-to-a-simultaneous-local-contradiction) also shows why imposing a fixed list of additional local square tests cannot close this gap. The next issue is whether the assignments at primes dividing the coefficients can be reconciled with the **actual** primitive divisors of both factors.

## Reproducing the polynomial checks

[The audit](four32.py) builds the ordinary signed last layer at $Q=q^2$ by exact polynomial division of the Lucas recurrence. It takes all odd indices in $31\le n\le60$ with $d$ even and at most 12, and uses $s=5$. It solves in the even subspace under exchange of the two radical series and checks the resulting integer vector against **all** original equations, including the coefficient bound. It forms the nonzero norm polynomial by exact arithmetic, removes the zero at the origin and checks the degree bound.

The final modular test supplies a way to remove the exceptional list at a chosen index without finding any rational roots. If the leading coefficient is nonzero modulo a prime and there is no affine root there, the homogenization has no projective root modulo that prime. A reduced rational root is then impossible. The check log gives the first such certificate found per matrix, with zero reserved for an inconclusive search. A separate test lifts the radicals at an input divisible by a local prime and checks divisibility through order $J$ for all choices of the initial signs. At 2 it computes one more bit because opposite unit roots agree modulo two. These finite checks test the general construction and do not contribute any prime-factor hypotheses to the proof.
