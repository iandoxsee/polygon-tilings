# Letting the number of prime bases grow

**Further proof draft.** For any fixed coprime nondegenerate Lucas or Lehmer sequence with complex roots, take $X$ sufficiently large. There are absolute constants $\kappa,c>0$ and a constant $\nu>0$ depending on the sequence with the following property. For **each** integer $1\le r\le\kappa\log\log X$ at most $O_{A,Q}(X^{r-c})$ ordered tuples of distinct primes $p_1,\ldots,p_r\le X$ have even a single failure at
$$
 n=M\prod_{i\in J} p_i^{a_i},\qquad
 \varnothing\ne J\subseteq\{1,\ldots,r\},\qquad
 1\le M\le(\log X)^\nu,\qquad a_i\ge1.
$$
A failure means that no prime outside the discriminant first divides the sequence at $n$ to an odd power. Here $M$ is an arbitrary integer in the stated range. It can be chosen **after** the primes, as can the subset and every exponent. All logarithms are natural.

The exception bound is still a power saving relative to the number of distinct prime tuples, since $(\log X)^r=X^{o(1)}$. It is a statement about choosing primes up to a common bound. It leaves arbitrary individual indices open.

We give the uniformity details for the [rotation argument](rotation-cube.md). The new issue is that usable signs could in principle occupy a diminishing fraction of the circle. Counting pairs of nearby reduced residues prevents this.

![The reduced residues modulo thirty cut a circle into alternating sign intervals.](growing-cube.svg)

## 1. Why neither sign can disappear

Write $m=\varphi(M)$. For any subset $I$ of at least $m/2$ reduced residues modulo $M$, take the points $u/M$ on the unit circle for $u\in I$. We allow the single point 0 for $M=1$. Consider two copies of their cyclic gaps, each scaled by $1/2$. **Any half of these gaps have total length at least $1/256$.**

Indeed for a positive shift $j$, the count of ordered reduced pairs with difference $j\bmod M$ is
$$
 M\prod_{\substack{\ell\mid M\\\ell\mid j}}(1-1/\ell)
 \prod_{\substack{\ell\mid M\\\ell\nmid j}}(1-2/\ell)
 \le \frac{m^2}{M}\sum_{e\mid(M,j)}\frac{\mu^2(e)}{\varphi(e)},
$$
where the products are over primes. This follows prime by prime from the Chinese remainder theorem. Summing over $1\le j\le H$ gives at most $3Hm^2/M$, since
$$
 \prod_\ell(1+1/(\ell(\ell-1)))\le
 \exp\left(\sum_{i\ge2}1/(i(i-1))\right)<3.
$$
Taking $H=M/(32m)$ gives fewer than $m/8$ short gaps even before restricting the possible endpoints. In the doubled list fewer than $m/4$ gaps are shorter than $1/(64m)$. Half the list contains at least $m/2$ entries. The assertion follows.

In the notation of [§3 of the rotation argument](rotation-cube.md#3-finding-enough-primes-with-a-common-period), the set $I$ of embeddings has cardinality $[\mathbb Q(g,\zeta_M):\mathbb Q(g)]\ge m/2$ since $\mathbb Q(g)$ is quadratic. Multiplication by $d$ prime to $M$ preserves the size. In the variable $x=d\theta/(2\pi)\bmod1$, the zeros of the sign product occur at $2x=-du/M\bmod1$. They give exactly the doubled gaps above. The sign alternates, so each sign occupies at least $1/256$ of the circle, uniformly in $M$ and $d\bmod 2M$.

## 2. Counting usable primes uniformly

As in the fixed proof, let $W$ be the least power of two at least $r$, and take $Y=(\log X)^{1+\delta}$ with $0<\delta<1/4$ to be chosen. Then $2W=O(\log Y)$. We show that an absolute positive proportion of the primes $Y/2<d\le Y$ with $d\equiv1\bmod 2W$ are usable when $M\le Y^\nu$ for sufficiently small $\nu$.

**Period at two.** With $T=Q(h+h^{-1})$ and $Z_j$ as in the fixed proof, $D_j=N_{K/\mathbb Q}(Z_j)$ has a period modulo four on odd indices $j\ge3$ dividing $c_1 M$ for a fixed integer $c_1=c_1(A,Q)$. If $Q$ is odd, $g$ has fixed finite order modulo four at two in its quadratic field. Thus $h$ has order dividing $c_2 M$ there in the extension. Increasing $j$ by $8c_2 M$ leaves the geometric sum unchanged modulo four by grouping full periods, and preserves the prefactors. If $Q$ is even, then $Z_{2i+1}\equiv T^{i-1} Z_3\bmod4$ for $i\ge1$. At each dyadic place the two algebraic integers $Qg,Qg^{-1}$ reduce modulo four to $0,A-2Q$ in some order because their product is divisible by four and their sum is odd. Hence $T^{2M}\equiv1\bmod4$. Congruences descend by ideal contraction and the integer norm preserves them. For prime $d$ in the range, $D_d$ is odd. At two over odd $Q$ the residue order of $g$ divides 3, so the order of $h$ divides $3M$ and cannot equal $d$. Over even $Q$ use the unit calculation of the fixed proof.

**Prime sums.** Choose a common modulus $f=\operatorname{lcm}(c_1M,2M,2W)$, of size $O_{A,Q}(M W)$. On each reduced class modulo $f$ lying over one modulo $2W$, usability requires one designated sign of the real product. By §1 this is a union of at most $2M+1$ intervals of total length at least $1/256$. There is a trigonometric polynomial minorant of degree $O(M^3)$ with absolute bounded coefficients and mean at least $1/512$. For example taper the indicator linearly to zero within $1/(10000M)$ of every endpoint, using the smaller ramp when two ramps overlap. This loses at most $6/10000$ in mean. Convolving with the Fejér kernel of degree $N$ costs $O(M\log(2N)/N)$ uniformly by its first absolute moment. Take $N$ a sufficiently large constant times $M^3$ and subtract that error. The finitely many intervals may wrap around the circle.

Expand the progressions by additive characters. For the nonconstant terms the frequencies are
$$
 \xi=l\rho+b/f,\qquad \rho=\theta/(2\pi),\qquad 0<|l|\ll M^3 .
$$
The Baker–Wüstholz lower bound applied to the fixed nontorsion algebraic number $e^{i\theta}$ and $-1$ gives $\|j\rho\|\gg j^{-C}$ for integers $j>0$ and some fixed $C>1$. Therefore $\|q\xi\|\gg f^{-1}(|l|fq)^{-C}$. Dirichlet approximation with denominator limit $\lfloor\sqrt Y\rfloor$ yields a reduced approximation of error at most $q^{-2}$ with
$$
 Y^{1/(3C)}\le q\le\sqrt Y
$$
if $\nu<1/(1000 C^2)$ and $Y$ is large, since $f\le Y^{2\nu}$ and $|l|\le Y^{4\nu}$. The classical Vaughan bound for the sum of $\Lambda(n)e^{2\pi i n\xi}$ up to $T\asymp Y$ is
$$
 \ll (Y/\sqrt q+Y^{4/5}+\sqrt{Yq})(\log Y)^4.
$$
Removing prime powers and partial summation bound the corresponding unweighted prime sum by $O(Y^{1-1/(7C)})$. The accumulated error over progressions and harmonics is $O(f M^3 Y^{1-1/(7C)})$, since the additive expansion of each progression has coefficient norm one. This is $o(Y/(\varphi(2W)\log Y))$. The constant modes count every prime in the selected progression modulo $2W$ with weight at least $1/512$, since $f<Y/2$. Siegel–Walfisz for this small modulus proves the positive proportion. We have not assumed uniform prime counts in progressions modulo $f$.

**Common exponent period.** Take $H=\lfloor Y^{1-2\delta}\rfloor$, $L=H!$. The loss to $d-1\nmid L$ in this progression is
$$
 \ll \frac{(\delta+o(1))Y}{\varphi(2W)\log Y}
$$
with absolute constant. Indeed the higher prime powers in [the shifted-prime bound](tower-subgroup.md#3-many-test-primes-share-one-period) cost $O(YH^{-1/4})$ even without the progression. For $d=bq+1$, $q>H$ prime, we have $2W\mid b$. Thus the sum of $1/\varphi(b)$ over $b\le Y/H$ now costs at most $O((1+\log(Y/H))/\varphi(2W))$ by $\varphi(uv)\ge\varphi(u)\varphi(v)$. Choose an absolute $\delta>0$ small enough. This leaves $\gg Y/(W\log Y)$ tests.

## 3. Uniformity of the arithmetic reduction

First work with the full subset. The discarded progressions cost $O(rX^{r-1/2}+r^2 X^{r-1}\log X)$. For one prime, the order $M$ at $p>\sqrt X$ is impossible for large $X$ since $p$ would divide the nonzero norm of $Q^M(g^M-1)$ of size at most $\exp(O_{A,Q}(M))$.

Let $B=M\log(2M)$. The field $K$ in the fixed proof has degree at most $M$ and log absolute discriminant $O_{A,Q}(B)$ by the cyclotomic discriminant formula, the compositum discriminant bound and the relative discriminant formula. The places $S$ over $2MQ A\Delta$ have sum of log norms $O_{A,Q}(B)$. Write $(G_N)=\mathfrak b^2\mathfrak c$ with $\mathfrak c$ squarefree on $S$. For each possible ideal class of $\mathfrak b$, take an integral representative $\mathfrak b_0$ of norm at most $\exp(O_{A,Q}(B))$ by Minkowski. There are at most $\exp(O_{A,Q}(B))$ ideals up to this bound by estimating the Dedekind zeta function at 2 by $\zeta(2)^{[K:\mathbb Q]}$. For each compatible pair choose a generator of $\mathfrak b_0^2\mathfrak c$ and multiply by representatives of the ordinary units modulo squares, at most $2^{[K:\mathbb Q]}$ choices by Dirichlet's unit theorem.

This gives at most $\exp(O_{A,Q}(B))$ possible $\lambda$ in (1) of the fixed proof. For **each separately**, its support has sum of log norms $O_{A,Q}(B)$. Remove the tests meeting $S$ or this support after choosing $\lambda$. Each such place costs at most two primes $d$ by the reduced order or characteristic condition in §1 there. Thus $O_{A,Q}(B)$ tests are lost per choice, negligible compared with the supply in §2.

## 4. Summing over every choice

Use the [moment bound](rotation-cube.md#4-a-counting-argument-using-small-products-of-tests) with $D\gg Y/(W\log Y)$ tests, $\eta=2^{-r}$ and $m_0=\lfloor\log X/(4\log Y)\rfloor$. The discrepancy there is at most a constant times $rY^{2m_0}/X$, by telescoping the coordinate probability measures. Take $\kappa=\delta/(8\log 2)$. Then
$$
 \frac{\eta^2 D}{m_0}\gg\frac{(\log X)^{3\delta/4}}{W}
 \ge(\log X)^{\delta/2}
$$
for large $X$. The first moment-bound term is at most $X^{-\delta/(8(1+\delta))+o(1)}$. The second is at most $X^{-1/2+\delta/(16(1+\delta))+o(1)}$ by the same inequality on $r$.

The number of choices of multiplier, square class and exponent residues costs $X^{o(1)}$, since $B=o(\log X)$ and $rH\log H=o(\log X)$. For subsets of size $j$ apply the full result in dimension $j$ and allow the other $r-j$ coordinates freely. The additional $2^r=X^{o(1)}$ choices are harmless. This proves the claim with $c=\delta/(16(1+\delta))$.

## Scope and checks

The [integer audit](audit_gaps.py) checks the exact pair counts and the gap bound on 1,203 moduli. It includes 13,233 shifts and 6,007 choices of subsets, some losing half of the points. The analytic and number-field bounds are paper arguments. The [rotation identity](RotationCube.lean) and its [interpretation on groups](RotationTable.lean) have been checked in Lean.

For exponential sums and primes in progressions see R. C. Vaughan, *The Hardy–Littlewood Method*, second edition, and H. Davenport, *Multiplicative Number Theory*, third edition. For the logarithmic form bound see A. Baker and G. Wüstholz, *Logarithmic Forms and Diophantine Geometry*. The remaining background is listed in the fixed proof. This argument needs external review, especially the simultaneous dependence on $M$ and $r$. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the research, checks and exposition.
