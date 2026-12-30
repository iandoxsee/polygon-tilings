# Moving rational cutoffs at the half endpoint

**Proof draft for independent review.** Use the [returning-prime assumptions](lower-overlap.md). The coefficients are coprime, the roots nonreal, $Q\equiv2\bmod4$, the odd radical of the index is $m=Mq$ with $M\ge5$ and largest prime $q$, and the index lies outside $m,2m,4m$. Assume a witness is missing and $q$ occurs to odd valuation in the cyclotomic factor. Define
$$
 X=m-2K-2,\quad Y=M-2\lfloor K/q\rfloor-2,\quad
 Z=M-2\min(K\bmod M,M-1-(K\bmod M))-2 .
$$

Fix $0<\varepsilon,\eta,\kappa<1/4$. Assume $X\le m^{1-\varepsilon}$ and every prime factor of $M$ is at least $m^\kappa$. When $M$ is prime, the second condition follows for $\kappa\le\varepsilon$ from $X\ge q$ for large $m$. Put
$$
 \tau=\min(\varepsilon,\eta,\kappa)/4,\qquad \delta=\tau/40.
$$
For sufficiently large $m$ depending only on the fixed parameters, **simultaneously** for the reduced fractions $0<r/d<1$ specified below,
$$
                        |Z/M-r/d|>m^{-\eta}.                 \tag{1}
$$
Take $d\le m^\delta$. Write $d=g f$ with $g$ a power of two and $f$ odd. Any one of the following suffices.

* The numerator is even.
* $f=1$.
* $f>1$ and some power of two $2\le H\le 2m^\delta$ satisfies $H\equiv\pm1\bmod f$ and
$$
 R(f,H):=\sum_{\substack{k,w\ge1\\kwf<H}} \operatorname{div}(H-kwf)
                       \le\log m/(\log\log m)^2,                     \tag{2}
$$
where $\operatorname{div}$ counts positive divisors.

Thus **every** denominator up to $c\log_2\log m$ for each fixed $0<c<2$ works, as does any permitted $d$ whose odd part is at most that bound. For this consequence the threshold may also depend on $c$. Indeed for $f>1$ take $H=2^{\varphi(f)/2}$. If $f$ is a prime power then $H^2\equiv1\bmod f$ implies $H\equiv\pm1\bmod f$ since the odd prime cannot divide both neighbors. Otherwise each prime-power component has totient dividing $\varphi(f)/2$, so $H\equiv1\bmod f$. There are at most $H(1+\log H)$ pairs $k,w$ and the standard divisor bound gives $R\ll_\xi H^{1+\xi}$ for any $\xi>0$. To see the bound directly, for each fixed $a>0$ one has $j+1\le p^{aj}$ for every $j\ge0$ once $p^a\ge2$, and the finitely many smaller primes cost a fixed factor. Use $a=\xi/2$ and absorb the logarithm. Choosing $(1+\xi)c/2<1$ proves (2) since $H\le(\log m)^{c/2}$.

For odd parts $2^j+1$ and $2^j-1>1$ take $H=2^j$. In the first case $R=0$, in the second $R=1$. These families can grow on a power scale. The [previous proof](rational-lifts.md) fixed the rational before choosing the threshold. We do not cover every denominator up to $m^\delta$.

**Idea.** Space two test points by twice the denominator. Every possible boundary hit in the folding argument now occurs at a slope divisible by that denominator. Even when the number of folds grows, few histories can pass through such a slope. We count them before applying an oscillation estimate.

![A comparison of three possible denominators](moving-lifts.svg)

## 1. A progression of test points

Suppose (1) fails. Even numerators are already impossible by [filtered descent](filtered-descent.md), using its approximation exponent $\delta$. A distinct fraction with denominator at most $m^\delta$ is at least $m^{-2\delta}$ away, while the two errors sum to at most $m^{-\eta}+m^{\delta-\varepsilon}$. Hence take $r$ odd. As in that proof $X\ge q>\sqrt m$ and $1\le Y\le X/q$ for large $m$.

Put $N=m^\tau$, and set $H=1$ if $f=1$. Choose
$$
 N\le t\le2N,\qquad t\equiv1\bmod W,\qquad
 W=4d g^2 H,\qquad s=t+2d.
$$
Then $s,t$ are odd and coprime. Write $B_b(a)$ for the [mixed parity](odd-triangle.md#1-the-exact-test) on $1\le y\le Y$, $(y,2M)=1$, with test
$$
 |k+ay/M|_{2b}\le bZ/M,\qquad k\equiv(b-ay)M^{-1}\bmod 2b
$$
using modular division and distance to a multiple of $2b$. For the small distinct positive arguments below,
$$
 B_b(a)=B_a(b)\quad\text{for opposite parities},\qquad
 B_t(s)+B_s(t)=\#\{1\le i\le X/s:(i,2m)=1\}\pmod2.         \tag{3}
$$
Indeed the upper list cannot wrap and the upper equality is impossible for opposite parities.

Use the strict version $F_b(a)$ with $|k|_{2b}<br/d$. Only equality can cause a discrepancy, since all arguments are $O(gHN)$ and $d\,gHN(m^{-\eta}+Y/M)=o(1)$. All positive arguments are below the least prime factor, twice their maximum is below $M$, and their maximum times $2X$ is below $m$.

## 2. Lifts and folds

For $(b,v)=(t,s)$ or $(s,t)$ the original pair has no tie since $(b,d)=1$. Set $z=k_0/b$ where $k_0=(b-vy)/M\bmod 2b$. Apply [the dyadic identities](rational-lifts.md#2-turn-odd-pairs-into-opposite-pairs) to $G_{r/d}(z)=[|z|_2<r/d]$. Here are details of the varying parameters.

At each power $L<g$ use $\lambda=L$. If $f>1$ finish with $L=gH,\lambda=g$. For $L=1$ use numerator $2d\lambda$ and denominator $b$. For $L>1$ use denominator $Lb$ and numerators
$$
                   (2j+1)b+\lambda(v-b),\quad 0\le j<L .
$$
For each odd $y$ the $L$ residues are the lifts of $b+\lambda k_0\bmod 2b$ since the step cycles through them. The sum of strict bits is $1+G_{1-c}(\lambda z)$ for $c=|Lr/d|_2$, by counting a progression of spacing two in an open interval. The same formula holds for $L=1$ up to reflection. There is no tie since $d\nmid Lb$. Successive uses of
$$
 G_c(x)=1+G_{1-c}(x)+G_{|2c|_2}(2x)\pmod2
$$
recover the desired bit. At $f=1$ stop with $c=1/2$ using just the complementary bit and a constant. Otherwise $|Hr/f|_2=1-|r/f|_2$ since $H$ is even, $r$ odd and $H\equiv\pm1\bmod f$. This supplies the last bit. The intervening tests avoid both boundaries by the same divisibility condition.

Consider a strict count just obtained. Folding its numerator modulo twice its denominator up to sign preserves it. Swapping the two entries preserves it after adding the two actual-versus-strict corrections by (3). For $L>1$ fold first so the positive slopes in $b$ start at $L,u$ with $u$ odd, $0<u<L$. Every such $u$ occurs twice. For decreasing slopes $v_0>s_0>0$ fold the larger by the nearest even multiple of the smaller, then continue with the smaller and the new slope. Opposite parity prevents a tie between nearest even multiples. Thus the positive slopes decrease strictly until the last positive slope 1 by coprimality. Use the corresponding folds on the affine arguments, swapping as needed. All offsets are multiples of $2d$.

To check sizes, the absolute determinant of the two rows (slope, offset) is $\Delta=2d\lambda L$ throughout. For adjacent positive slopes the two ratios of offset to slope differ by at most $\Delta$. There are at most $L+2$ stages. Hence every such ratio is $O((L+2)\Delta)=o(N)$, justifying the orientations and sizes above. At slope zero the absolute constant is $\Delta$. End with this constant as denominator, swapping once if required. For $L=1$ this is the first swap. The terminal strict count is fixed on the progression since $2\Delta\mid W$ and its numerator has slope one. The constant denominator cannot produce a tie since $\Delta r/d$ is even and $k$ is odd in opposite-parity tests.

## 3. How many swaps can see a boundary?

A tie requires a denominator divisible by $d$. Since $b\equiv1\bmod d$ and the offsets are multiples of $2d$, its slope must be divisible by $d$. This cannot happen for the levels $L<g$. At the final level $L=gH$ the slope $L$ is also excluded since $f>1$ is odd. Consider a visit to slope $s_0=kd$ with previous slope $v_0>s_0$. The pair is coprime. Write
$$
 L=A v_0+B s_0,\qquad u=C v_0+D s_0 .
$$
The rows have determinant $\pm1$ and $A>|B|$. Indeed they start as the identity. A step $v_0=2a s_0\pm w_0$ with $a\ge1$ replaces the first row by $(2a A+B,\pm A)$ and similarly for the second.

Since $g\mid L,s_0$ and $(v_0,s_0)=1$, we have $g\mid A$. Consequently
$$
 H=(A+B)kf+(A/g)(v_0-s_0).
$$
Put $w=A+B>0$. Each $k,w$ in (2) and positive divisor $A/g$ of $H-kwf$ determine $s_0,v_0,A,B$. For each determinant sign the bottom row is unique up to adding multiples of the top row by coprimality of $A,B$. Thus $u$ is fixed modulo $L$, hence fixed in $(0,L)$. This counts at most $2R$ visits across the distinct starting slopes. Each occurs for two original lifts, has at most two incident swaps and can occur at either end of (3). There are $O(R)$ corrections in all, even for enormous $g$. For example $d=28$ gives $g=4,f=7,H=8$. The only possible pair is $(v_0,s_0)=(29,28)$.

## 4. Form of a correction

For a swap with current numerator $a'$ and denominator $b'$ the actual entries are coprime. This holds initially by $(b,2d\lambda)=1$ and the odd numerator at even $L$, and survives all operations. By [the boundary calculation](rational-lifts.md#3-track-boundary-errors-instead-of-discarding-them), if $d\mid b'$ and $b'/d$ is odd the correction counts, for $\sigma=\pm1$,
$$
 y=b'n/d,\qquad 1\le n\le dY/b',\quad (n,2M)=1,\quad
 a'n\equiv d-\sigma rM\bmod 2d,\quad \sigma a'n\le dZ-rM .
$$
Otherwise it vanishes. The congruence selects at most one odd class modulo $2d$ since $(a',d)=1$. That class is fixed on our progression. Apply inclusion-exclusion for $M$ with divisors $e$. The substitution $n=e i$ preserves a single odd class since $(e,2d)=1$. The two endpoints are $dY/(e b')$ and $|dZ-rM|/(e a')$. They exchange order at most once. Counts up to either endpoint, strict or weak, have parity periodic with period $4d$ in the endpoint, with at most two jumps per period. This follows by adding two representatives of the class. Negative or zero bounds can be dealt with by a constant bit.

After dividing by the period, all correction phases are $U/(t+c)$ with $c=o(N)$ and
$$
                 0\le U\le Y+|Z-rM/d|\ll X m^{-\tau}.
$$
Here $M<q\le X$. The number of divisors is bounded in terms of $\kappa$. The deletion terms on the right of (3) have the same form with numerator $X/(4e)$ for $e>1$ dividing $m$. The main phase is $X/(4(t+2d))$. Its parity sign alternates between the two semicircles cut out by counting positive odd integers. It has mean zero.

## 5. Why a growing number of corrections is harmless here

For clarity we give the quantitative argument. There are $O(1+\log m/(\log\log m)^2)$ auxiliary phases and as many possible changes in which endpoints are used. If (3) holds throughout the progression, the product of all the active parity signs, including the main one, is constant up to a fixed sign. We show its normalized sum is $o(1)$, also allowing the constant factors to change at branch points.

Write $t=1+Wn$, $T=N/W\gg m^{\tau-4\delta}$. Normalize sums by $T$. With frequencies bounded by $B=\lceil(\log m)^8\rceil$, every linear combination using the main phase with nonzero integer frequency $h$ has exponential sum $O(m^{-c_0})$ after normalization, uniformly on subintervals, for some $c_0>0$. Indeed as a function of $n/T$ its derivatives of any fixed order $l$ are comparable in absolute value to $|h|X/N$ with constant sign, since the other terms together have relative size $O(B(1+\log m/(\log\log m)^2)m^{-\tau})$ even after differentiation. The leading scale is at least $m^{1/2-\tau}/4$ and at most $m^2$.

Here and below use the [elementary differencing estimate](filtered-descent.md#3-a-reciprocal-phase-on-primes) before its prime-sum step. More explicitly for scale $m^\rho\le V\le m^2$, choose a fixed integer $l>10/(\tau-4\delta)$, take $l-2$ differences with shifts up to $\lfloor T V^{-1/l}\rfloor$, discarding the bottom fraction $V^{-1/l^2}$. The final second derivative has magnitude comparable to $\lambda=V T^{-l}\prod h_i$ by the integral formula. Thus $V^{1/l}\ll T^2\lambda\ll V^{2/l}$ and the second derivative estimate saves a fixed power even with normalization by $T$ on subintervals. The discarded fraction, reciprocal shift range and iterated square roots all preserve some power saving. This gives $c_0$ above independently of the auxiliary scales. For any fixed $\rho>0$ it also gives a power saving, possibly smaller, for each individual auxiliary phase with $U/N\ge m^\rho$ at every nonzero frequency through $B$.

Choose $0<\rho<\min(c_0/3,(\tau-4\delta)/3)$. Each phase with $U/N<m^\rho$ crosses $O(1+m^\rho)$ jumps by monotonicity. Partition into $O((1+m^\rho)(1+\log m/(\log\log m)^2))$ intervals including the endpoint comparisons, isolating any ties if necessary. These small phases now contribute constant factors.

Replace each remaining periodic sign function, including the main one, by its convolution with the Fejér kernel of order $B$. The polynomials are bounded by one in magnitude and the main polynomial has zero constant coefficient. Outside distance $a=(\log m)^{-2}$ of a jump the pointwise error is $O(1/(Ba))$ by integrating the kernel bound $O(1/(B\|x\|^2))$, with $\|x\|$ the distance to an integer. For each phase the proportion within $a$ of a jump over the **whole** progression is $O(a)$ by the Erdős–Turán discrepancy inequality with cutoff $B$ and the individual power saving. Equivalently, convolve the indicators of the doubled neighborhoods with the same kernel, which gives majorants there after multiplication by two, and sum the $O(B)$ Fourier coefficients using that saving. The total normalized error is $o(1)$ by summing over all phases once, regardless of which are used on each interval.

Every term of the product expansion contains a nonzero main frequency. On each interval the sum of absolute coefficients is at most
$$
 (2B+1)^{O(1+\log m/(\log\log m)^2)}=m^{o(1)} .
$$
Thus the total normalized sum is $O(m^{\rho-c_0+o(1)})+o(1)$, a contradiction.

## Checks and limits

[MovingLifts.lean](MovingLifts.lean) checks the matrix update, coefficient inequalities and determinant identity in §3. The [audit](audit_moving_lifts.py) tests the synthesis, progression and visit bound independently. The reciprocal estimates, arithmetic reductions and full proof still require review. In particular the number of corrections can exceed our budget when the first power of two congruent to either sign is large relative to $f$. This is a restriction on a hypothetical failure, not a theorem for all Lucas indices.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.

## 6. Combining the two restrictions

Here is what the [directed estimates](directed-lists.md) and the moving cutoffs say together. Keep the hypotheses above and take $\eta=\varepsilon/2$. Apply [filtered descent](filtered-descent.md) with exponent $\delta$. It gives, after reduction, a fraction of odd numerator with
$$
 1\le d\le m^\delta,\qquad 0<r<d,\qquad
 |Z/M-r/d|\le m^{\delta-\varepsilon}<m^{-\eta}.
$$
Write $d=gf$ as above. The odd part $f$ must exceed $c\log_2\log m$ for each fixed $0<c<2$, cannot be one away from a power of two, and fails the full test (2) for every eligible $H$. At the same time
$$
 \min(r,d-r)>\tfrac12 d\,M^{-10/\log\log M}.
$$
Indeed the directed bound exceeds twice the approximation error eventually. In particular if $d\ge M^{20/\log\log M}$ then both $r$ and $d-r$ must exceed $\sqrt d/2$. This last inequality is conditional on that size of $d$. The argument leaves a genuine gap for slowly growing odd parts with costly doubling orbits. It also leaves a middle interval of numerators for large denominators.
