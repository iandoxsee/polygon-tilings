# Five intervals at every retained prime power

**Proof draft for independent review.** Instead of trying to construct new real cyclotomic units at every rational number, change the angle being tested. The same cyclotomic value admits many different presentations. Keeping prime powers in the conductor gives more centers in the original angle and also lets us reach every coefficient parity.

Take coprime nonzero integers $P,Q$ with $P^2<4Q$ and nontorsion root ratio. Write $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$ and call a prime outside the discriminant a witness at $n$ if it first divides there and occurs to odd order. Take $P>0$ by changing alternating signs and put $\theta=\arccos(P/(2\sqrt Q))/\pi$.

Write $n=2^c N$ with $N$ odd. Select **any** divisor $D$ of $N$ containing every odd prime of $n$. Write
$$
       D=M R,\quad R=q^b,\quad q\text{ the largest prime},\quad
       (M,q)=1,\quad M\ge5 .
$$
Set $t=n/D$ for odd $n$, $t=n/(2D)$ otherwise. We require $4\mid Q^t$ when $Q$ is even. This costs just the choice $t=1$ when $Q\equiv2\bmod4$. Set
$$
  \rho=\begin{cases}\|t\theta\|&c=0,\\
                1/2-\|t\theta\|&c>0,\end{cases}
  \qquad K=\lfloor D\rho\rfloor
$$
with distance to the nearest integer. For $0\le x\le1/2$ let $F_x$ denote the unit pairs at distance at most $Dx$ from zero modulo $D$. Put $F=F_\rho$. A center $u$ is used **only when $F\ne F_u$**. Testing that qualification requires no sequence terms. A sufficient test is $|K-uD|>2\cdot4^k+2$ when there are at most $k$ distinct primes in $D$, by inclusion-exclusion.

![Four comparisons cancel the short cutoff in columns and the fixed cutoff in rows.](power-centers.svg)

## Result

Fix $k$ bounding the number of distinct odd primes and fix $0<\varepsilon<1$. For all sufficiently large $D$, uniformly in the coefficients and exponents, a witness exists if at some usable center
$$
 u\in\{0,1/6,1/4,1/3,1/2\},\qquad
                   |K-uD|\le10^{-10}D^{3/4}.                  \tag{1}
$$
If $M\ge D^\kappa$ for fixed $\kappa>0$, one may replace the right side by $10^{-10}R\sqrt M$. The threshold may depend on $\kappa$. Two further variants are useful.

* With no odd valuation at $q$ in the homogeneous cyclotomic factor, the radius is $D^{1-\varepsilon}$. In particular this works if $H=n/q^{v_q(n)}$ divides neither neighbor of $q$.
* The same larger radius applies if $q>11$ lies outside the [60 classes](return-filter.md#2-the-four-tests) modulo 9240, as explained in §5.

Thus the radius in (1) can be replaced by $10^{-10}D^{1-1/(2(b_0+1))}$ for each **fixed** $b_0\ge1$ if $b\ge b_0$. Indeed in the remaining return case $M<q$, so $M\le D^{1/(b_0+1)}$. If $M<D^{1/(2(b_0+1))}$ use the estimate $L>R^{1-\eta}$ of §3 with sufficiently small fixed $\eta>0$, where $L=|K-uD|$. Otherwise use $R\sqrt M=D/\sqrt M$.

In the original angle the grid includes $j/(6t)$ and $j/(4t)$ in $[0,1/2]$ by reflection and translation. The tested radius scales by $1/(Dt)$ with at most $1/(Dt)$ rounding error. The centers for different $t$ can coincide. These grids do not imply coverage of the whole interval. Exact equality of words at a center is a real limitation of the general statement.

## 1. One normalization for all coefficients

Take $\alpha,\beta=\sqrt Q\exp(\pm i\pi\theta)$ and $A=\alpha^t,B=(-1)^{[c>0]}\beta^t$. Then
$$
 C_n=\Phi_n(\alpha,\beta)=\Phi_D(A,B),\quad
 Z_0=L_0-J(\zeta+\zeta^{-1}),\quad L_0=A^2+B^2,\quad J=AB,
$$
where $\zeta$ has order $D$. The first identity follows by substitution and $\Phi_{2D}(x)=\Phi_D(-x)$. The integers $L_0,J$ are coprime by reduction at primes of $Q$. The norm of $Z_0$ in the real cyclotomic field is $C_n$ by pairing inverse roots. Its signs give $F$ up to complement since $L_0/J=2\cos(2\pi\rho)$.

For $J$ even, $L_0\equiv1\bmod4$ by $L_0=(\alpha^t+\beta^t)^2-2Q^t$, so put $Z=Z_0$. For odd $J$ choose $a$ from $\{-1,1,2\}$ congruent to $L_0/J\bmod4$. Indeed $L_0$ is odd or twice an odd number. Choose $\lambda=\pm1$ congruent to $J\bmod4$ and put
$$
                  Z=Z_0/(\lambda(a-\zeta-\zeta^{-1})).
$$
The denominator is a unit. For $a=2$ use $\Phi_D(1)=1$, and for $a=\pm1$ use the [geometric factorizations](rational-centers.md#1-two-orthogonality-statements). For $a=-1$ we need $D/(D,3)$ still to have two distinct prime divisors, which follows from $M\ge5$. Thus $Z\equiv1\bmod4$ and its negative sign bit up to a constant is
$$
                  W=F+T,\qquad T=0,\ F_{1/6},\text{ or }F_{1/3}
$$
according as no nonconstant denominator occurs, $a=1$, or $a=-1$. All word calculations use addition modulo two.

Under failure, every odd valuation of $Z$ is even except possibly at a single degree-one place over $q$. Indeed by [cyclotomic reduction](return-rank.md#1-locate-the-old-factor) a prime divisor $\ell$ sees order $n/\ell^{v_\ell(n)}$ for the ratio. Smaller odd index primes are impossible, while divisors outside $n$ are primitive with unchanged valuation. The equation for $\zeta+\zeta^{-1}$ singles out a unique degree-one place, since this generates the ring of integers and $J$ is a unit there. Write $E$ for the exceptional parity. If $E=1$ then $H\mid q\pm1$, so $M<q$ since $M$ is odd and divides $H$.

## 2. Isolating the short interval

Set $U=F_u$, $S=F+U$, and write $\langle X,Y_s\rangle=\sum X(j)Y(sj)$ on unit pairs. Use the test
$$
          B(s)=\langle S,W_s\rangle,
          \qquad\text{except when }T=U\ne0,\quad
          B(s)=\langle S,F_s\rangle .
$$
Here equality $T=U$ means the same named center. In the exception $S=W$. If $E=0$ the bit is constant over all units. If $E=1$ it is constant in each residue class modulo $M$ outside $\pm1$, while on $s\equiv1\bmod M$ it is a constant plus the Legendre bit at $q$.

Indeed the [inertia proof](inertia-overlap.md#1-pair-one-difference-with-the-original-element) works for $W$ at $D$ after replacing the uniformizer by $\zeta_{q^b}-1$. The inertia group is still given by the representatives $1\bmod M$. The real subfield loses no ramification there since $M>2$. The ratio under $s$ of the conjugate uniformizer to itself still reduces to $s\bmod q$. Complementation does not change autocorrelation. The remaining terms pair $W$ with translates of $U$ or $T$, or the reverse. Ratios of the corresponding conjugates are units by the geometric factorizations. For equal classes at $M$ they reduce to one at the exceptional place, since $\zeta$ there has order $M\ge5$ odd. Hilbert reciprocity with $Z$ gives equality of the two mixed bits as in [the earlier comparison](character-gaps.md#2-near-one-third-one-quarter-or-one-sixth). Equal weights remove any constant sign. This proves the test.

In particular $S=0$ is impossible if $E=1$, by choosing a nonsquare at $q$ in the class one at $M$. Thus **all five centers, including exact matches**, can be used when $q$ is known to have first index $H$. In that case $E=1$ by the [valuation calculation](return-rank.md#1-locate-the-old-factor).

We argue by contradiction on unbounded sequences. In every asserted forbidden range $L/D\to0$. Pass to subsequences as needed. Adding the extra prefix $T$ to the previous formulas can move the first crossing, so we give the details.

## 3. A first gap

**The counting input.** We use the [reciprocal estimate](power-gap.md#reciprocal-phases) on fixed progressions, with inclusion-exclusion over the distinct prime factors only. Here are conventions also used in §4. A list comprises positive integers in a fixed nonempty set of classes with a coprimality filter having at most $k+1$ primes, coprime to the class modulus. On passing to subsequences, primes are fixed or growing. A count through $X/s$ modulo two is a sum of periodic bits at $X/(es)$, where $e$ ranges over squarefree products of growing primes. The classes are rescaled by $e^{-1}$ in that modulus. Twice the fixed modulus times the product of fixed primes is a common period. Each primary bit ($e=1$) takes both values on open intervals by CRT. For $s$ on scale $V\to\infty$, bounded scales $X/(eV)$ give constant bits after subselection and restriction to a smaller fixed open interval of $s/V$ avoiding jumps. At limit zero use the right limit for positive arguments. Negative endpoints may instead be discarded before counting.

If $X/V\to\infty$ with $X$ polynomially bounded in $V$, the principal coordinate $X/s$ is uniform modulo the period and independent in any joint limit of all coordinates with numerator $o(X)$, including the other terms of the filter. Indeed any fixed Fourier combination using it has numerator asymptotic to a nonzero constant times $X$. Each growing coordinate separately is uniform, so strict and weak endpoint choices give the same limits. This is the [counting lemma](power-gap.md#the-coprimality-filter), and also applies with $s=B_0(j+\xi)$, $0\le\xi<1$, on scale $V/B_0$ in $j$, replacing $X$ by $X/B_0$. This last assertion requires polynomial growth relative to $V/B_0$ and follows by the same Taylor proof with a normalized displacement $o(1)$.

**Starting the return case.** For $E=1$ we have $L>R^{2/3}$ eventually. For completeness use the [character run](character-gaps.md#1-an-exact-test-at-a-given-prime) with $1\le j\le\lceil q^{0.30}\rceil$. If $q$ is fixed along a subsequence take $1\le j\le q$ instead. At an interior center use the multiplier $1-dMj$ with $d=1/u$. At the half use $1-(2j-1)M$ and at zero use $(2+(2j-1)M)/2$ with modular division. They are one modulo $M$, and their Legendre bits include both values by the [Burgess estimate](character-gaps.md) for a translated interval, omitting any nonunit. For fixed $q$ this follows instead by exhausting the field, and $M$ is bounded. If $L\le R^{2/3}$, all products of these numerators with $L+1$ are $o(D)$. At an interior center all its images have the same membership in the tested prefix after reflection about the center, since the multiplier is negative and fixes the center modulo $D$. The other boundary, if present, stays a fixed distance away on the normalized circle. At the half all images are near zero and hence inside $F$ and any nonzero $T$. At zero the numerator sends even entries near zero after halving and odd entries near the half. Thus any contribution of the extra prefix is fixed.

For the zero test put $v=2+(2j-1)M$. Both $v$ and $v/2$ give the same $F$ count, of units through $K/v$, since $vx=2y$ forces $x=2z,y=vz$ without wrap. The extra prefix at $v$ is also fixed. Now $v\equiv2\bmod M$ is nonspecial, so $B(v)$ is constant, forcing $B(v/2)$ to be constant. This contradicts the two characters, as do the constant tests at the other centers.

**Finite consequence with no bound on the number of primes.** For a known return $H$ and $1\le J_0\le q$, check both signs among the nonzero residues of the indicated multipliers through $j=J_0$ for the desired center. Then
$$
                      L+1\le R/(200J_0)
$$
suffices for a witness. Indeed the largest numerator has size at most $6MJ_0+2$, so displacement is less than $D/24$, smaller than every positive separation used above. The zero comparison has $(v+2)K<D$. Taking $J_0=q$ always works, giving radius $q^{b-1}/200$ for $L+1$. For $q$ sufficiently large the same Burgess argument gives $J_0=\lceil q^{1/4+\delta}\rceil$ for any fixed $0<\delta<1/4$, uniformly in $M,b$. This finite version and the bounded-support asymptotic version have different strengths.

**The moving boundary.** For now omit the two cases $T=0$ at endpoints. Let $j$ range over $S$, and write
$$
 j=uD+\sigma y/h,\quad \sigma=\operatorname{sgn}(K-uD),\quad
 0<y\le Y
$$
where $Y$ is the largest actual $y$. At $u=1/d$ ($d=3,4,6$), $g=(D,d), h=d/g$, take
$$
 (y,D/g)=1,\qquad y\equiv \sigma(hv-D/g)\bmod d\quad\text{for some }(v,g)=1.
$$
This follows from $hj=D/g+\sigma y$ as in [the short list](third-cutoff.md#2-a-short-difference-without-dividing-by-three). When $9\mid D$ and $3\mid d$ the classes already exclude multiples of three, so drop three from the extra coprimality filter. At zero take $h=1$ and the ordinary unit list. At the half take $h=2$ and the odd unit list. All lists satisfy $Y=hL+O_k(1)$ by inclusion-exclusion. In particular $Y\ge1$ by usability.

At an interior center require $s\equiv-1\bmod d$ and follow the ray $-u+\sigma z$ on the unit circle from $z=0$. At either endpoint require even $s$ and use $\sigma z$. Let $r$ be the first **strictly positive limiting** boundary distance. The following rule uses the boundary of $F$ at its limiting location and ignores the coincident short starting displacement.

* At an interior center take $2u$ for positive direction or $1-2u$ for negative direction. If an extra $T=F_w$ is used and $\sigma(u-w)>0$, take $|u-w|$ instead. This is the first encounter with the extra boundary. Otherwise that boundary comes after the first crossing of $F$.
* At either endpoint take $w$ from $T=F_w$.

Let $X= hD r$ corrected by $\pm h(K-uD)$ if the first crossing comes from $F$, using its true boundary. More explicitly use $h(K+uD)$ or $h(D-uD-K)$ in the positive and negative directions for that crossing. Put $V=X/Y$. For $1.01V<s<1.02V$, the largest displacement is between $1.01$ and $1.02$ times the first distance. No second macroscopic crossing occurs, since distinct limiting boundaries are separated by at least $1/12$. At an interior center the initial motion goes into $F$ when $K>uD$ and out when $K<uD$. Hence up to constants the bit is the parity of the list through $X/s$, with the appropriate strict or weak endpoint. **At zero only**, include also the count through $K/s$ from the starting boundary. This term has smaller numerator.

For $E=0$ and $L\le D^{1-\varepsilon}$, $V\gg D^\varepsilon$. If $Y\to\infty$ the counting input gives both parities, choosing the indicated progression and avoiding all fixed primes of $D$ by CRT. Growing primes discard $o(V)$ points. If $Y$ stays fixed, take $s$ immediately on either side of $V$ within a sufficiently small fixed relative tolerance. Only the largest $y$ changes, and both choices exist by inclusion-exclusion. Thus constancy is impossible.

For $E=1$ and $L\le R^{1-\eta}$ with fixed $\eta>0$, restrict further to $s\equiv2\bmod M$. This is compatible even when $3\mid M$ since $2\equiv-1\bmod3$. The progression has step comparable to $M$, and $V/M\gg R^\eta$. Only multiples of $q$ need deletion and cost a vanishing proportion when $q\to\infty$. For fixed $q$ impose $s\equiv1\bmod q$ as well by CRT, increasing the step by a fixed factor. Use this same convention in the endpoint progression below. Apply the shifted counting input with $X$ divided by the progression step, hence of order $R$. We have $Y\to\infty$ by the character test. Again both parities occur.

**The two omitted endpoints.** When $T=0$ use the autocorrelation on the ordinary units through $Z'=K$ at zero or the odd units through $Z'=D-2K-2$ at the half. This is the [complement calculation](power-gap.md#1-reduction-to-counts) and works without squarefreeness. For $E=0$ the same counting proof as there applies since coprimality only uses the radical, and the group has even size. In the return case suppose $L\le R^{1-\eta}$, so $Z'\gg R^{2/3}$. Take odd $s\equiv2\bmod M$ on a fixed subinterval of $[D/(5Z'),D/(4Z')]$. No wrap occurs and the count is through $Z'/s$. If $(Z')^2/D\to\infty$ the shifted counting argument applies. Otherwise take odd $s$ on scale $D^{1/10}$ and compare $s$ with $s+H'$ where $H'$ is a multiple of $2M$ asymptotic to $D/(4Z')$. Such a choice exists since $Z'/R\to0$. Avoid $\pm1\bmod M$ and require both units. If $M$ is fixed use $2\bmod M$, otherwise the two classes cost $o(D^{1/10})$ choices. Other fixed factors are avoided by CRT, and $q$ tends to infinity. The shifted argument $Z'/(s+H')$ varies by $o(1)$ since $(Z')^2=O(D)$. Restrict to a smaller fixed open interval after subselection to freeze its count. The unshifted count takes both parities. This completes the first gap $L>R^{1-\eta}$ in the return case.

## 4. Crossing the scale $R$

Take $E=1$, $M\ge D^\kappa$ and suppose $L\le10^{-10}D/\sqrt M$. We first treat all moving-boundary cases of §3. Thus
$$
              10^8\sqrt M<V\ll M R^{o(1)}
$$
since $r\ge1/12$ and §3 gives $L>R^{1-\eta}$ for each fixed $\eta>0$.

**If $L/R$ is bounded**, compare $s$ and $s+H'$ for $H'=12M\lceil V/(12M)\rceil$. As in [the shifted comparison](shifted-centers.md#3-when-a-single-class-is-too-short), $H'/V$ has a finite positive subsequential limit. Use $s$ as in the moving-boundary argument. Avoid fixed primes by CRT, deleting the vanishing fraction of remaining nonunits and the two special classes. For the shifted multiplier the list traverses a bounded number of periods, since $(s+H')Y=O(D)$. Each bit is a sum of counts at endpoints of size $O(D)$ divided by $s+H'$ and truncated to the list. On a smaller open interval of $s/V$ all decisions about truncation stabilize, by taking limits of the finitely many change points.

The principal unshifted coordinate $X/s$ is uniform independently of every other growing coordinate. Indeed a Fourier combination involving it has shape $A/s+B'/(s+H')$, with $A/X\to a\ne0$ and $B'/X$ converging after subselection. After normalization by $X/V$ its limit in $z=s/V$ has a pole at zero that cannot cancel. The [shifted differencing proof](shifted-centers.md#3-when-a-single-class-is-too-short) applies since all scales are polynomial in $V$ and convergence holds in every fixed derivative on the interval. This proof also gives marginal uniformity of each individual growing argument. Hence §3 contradicts equality of the bits.

**If $L/R\to\infty$**, then $V=o(M)$. Use $v=s,s+12$. Choose $s$ as above so both are units, also avoiding the special classes (for $u=0$ avoid $\pm2$ too). At each fixed prime outside the prescribed progression at most two residues are forbidden by coprimality. Put
$$
  B_0=\lceil M/s\rceil,\quad
  10^{-4}<B_0-M/s<2\cdot10^{-4},\qquad a_v=B_0v-M.
$$
Require $B_0$ to be $1$ modulo each fixed prime of $M$ outside 6. At interior centers require $B_0\equiv0\bmod d$ if $d$ is coprime to $M$, otherwise $1\bmod d$. When $d=4$ and $3\mid M$, impose $B_0\equiv1\bmod3$ as well. At zero use $B_0\equiv1\bmod6$, at the half $B_0\equiv2\bmod6$. These restrictions select an open interval modulo a fixed period for $M/s$. Multiples of growing primes cost $o(V)$ choices since $B_0\asymp M/V\to\infty$ and each occurs $O(1+V^2/M)$ times. Thus require $B_0$ a unit. The bounds give
$$
            2B_0<a_v<0.001V,\qquad B_0/V<10^{-15}
$$
eventually. The numerators are units since they are units modulo $M$ and smaller than $q$.

Compare $v$ to $a_v/B_0$, which agrees modulo $M$. For $j=uD+\sigma y/h$ on the list choose $k_0$ modulo $B_0$ with $B_0\mid a_v j+k_0 D$. This residue does not depend on $v$. At a threshold $f$ in the tested word the rational hit condition is
$$
        |a_v u+k_0+\sigma a_v y/(hD)|_{B_0}\le B_0 f,
$$
where the bars mean distance to the nearest multiple of $B_0$. For $F$ take $f=K/D$. For an extra fixed threshold take $f=w$. On changing $v$ by 12 the first term changes by a multiple of $B_0$. The displacement is below $0.001$ and the moving threshold differs from $B_0u$ by at most $2B_0/V$. Nonties have a margin at least $1/12$ at the limiting thresholds. Ties at $w$ are stable since the displacement has fixed sign. At $u=1/2$, $a_v$ is odd and $B_0$ even so a tie at $u$ is impossible. At an interior center a tie at $u$ requires $a_v\equiv\pm B_0\bmod d$. If $(d,M)=1$ this is impossible. Otherwise only the negative tie can occur by reduction modulo three. The positive displacement then moves inward with a larger cutoff, the negative outward with a smaller cutoff.

**A rectangle at zero.** The tie at zero is different. Compare $v/2$ with $a_v/(2B_0)$ as well. Both comparisons are legal by the choice of classes. The two rational $F$ counts agree **for the same $v$**. Indeed $a_v$ is odd and coprime to $2B_0$, and $(a_v+2B_0)K<D$, so both counts are precisely the unit count through $K/a_v$. For the extra threshold $w$ use the grid argument separately with each denominator. The residue $k_0$ is fixed also modulo $2B_0$, since the numerator changes by $12B_0$. Thus the sum of the two rational bits stays fixed when $v$ changes. On the integer side $v/2$ is an integer, its extra threshold has not been reached, and its only varying count is through $2K/v$. This additional numerator is $o(X)$.

**Separating the two counts.** The required equality now equates the bits at $s,s+12$ (or their respective two-term sums at zero). The principal coordinates $X/s,X/(s+12)$ are jointly uniform independently of all other arguments including $M/s$, by [the consecutive-count proof](shifted-centers.md#why-consecutive-counts-cannot-agree). Indeed for a combination involving either, the phase is
$$
 \frac{(A+B')/V}{z}-\frac{12B'/V^2}{z(z+12/V)},\qquad z=s/V,
$$
where $A/X,B'/X$ have limits not both zero. All other numerators are $o(X)$ since $X\asymp D$ and $M=o(D)$. At least one coefficient diverges in magnitude since $X/V^2\gg(R/M)(M/V)^2\to\infty$. Normalizing by the larger absolute coefficient gives a nonconstant rational limit with a pole at zero after subselection. All scales are polynomially bounded. The selection coordinate is individually uniform since $M/V\to\infty$. Thus after selection the two counts disagree on a positive proportion, a contradiction.

## 5. Finishing the endpoints and classes

Suppose $T=0$ at an endpoint and retain $E=1$, $M\ge D^\kappa$. Write $X=Z'$ as in §3. We have $X\ge D^{1/4}$ eventually and assume $X\le 3\cdot10^{-10}D/\sqrt M$.

At the half use the [opposite fraction](opposite-fraction.md#2-choosing-the-fraction-close-to-the-size-limit) directly. For clarity, take odd $s$ between $0.8\sqrt M$ and $0.9\sqrt M$. A unit $B_0$ just above $M/s$ gives numerator $B_0s-M$ opposite in parity to $B_0$, so no odd-list hit is possible in the absence of wrap. For $X/M\to\infty$ use $B_0=\lceil M/s\rceil$ selected by $M/s$ as there. Both size tests hold. For $X/M$ bounded use the first unit above $M/s$, within $2\cdot4^k$ by inclusion-exclusion. The sizes are $O_k(\sqrt M)$ and their products with $X$ are $o(D)$. The ordinary reciprocal estimate gives both parities for the count of odd units through $X/s$ since $X/\sqrt M\to\infty$ by §3. Only distinct primes enter the filter.

At zero we give a different comparison. Choose consecutive units $s,s+1$ and a unit $B_0$ with
$$
                     M/(s+1)<B_0<M/s .
$$
Then for $v=s,s+1$ the two fractions $(B_0v-M)/B_0$ have numerators of absolute value less than $B_0$, coprime to it. Consequently **both** give the unit count through $X/B_0$ when $2B_0 X<D$. The numerators are units at $M$ by construction and smaller than $q$ in magnitude. Thus §2 forces the counts through $X/s,X/(s+1)$ to have the same parity if $(s+2)X<D$ and $1<s<s+1<M-1$.

For $X/M\to\infty$ take $0.8\sqrt M<s<0.9\sqrt M$, avoiding $0,-1$ at the fixed primes of $M$ and deleting the negligible remaining nonunits. Take $B_0=\lfloor M/s\rfloor$, since the open interval has length above one and $s$ is a unit. Use $M/s$ to select a unit as before. Both size conditions hold, and the preceding two-coordinate proof works with shift one since $X/M\to\infty$ and the selection numerator $M=o(X)$.

If $X/M$ stays bounded take $s$ on scale $\sqrt X$ with $z=s/\sqrt X$ near a sufficiently small fixed positive number. The interval for $B_0$ has length greater than $2\cdot4^k$, giving a unit by inclusion-exclusion and size at $q$. Both products are $o(D)$ since $X=O(M)$ and $M<R$. Let $A_0$ be the common period of the fixed-prime filter. Choose the small interval so that $1/z^2$ lies between $lA_0+0.4$ and $lA_0+0.6$ for a sufficiently large fixed integer $l$. This is the limiting displacement of $X/s$ from $X/(s+1)$. The main periodic bit jumps at one, so a fixed open interval just above one modulo $A_0$ gives different bits. The unshifted coordinate is uniform. Every growing-prime deletion has displacement $o(1)$, hence contributes identical bits except on a vanishing proportion by marginal uniformity or avoidance of bounded-scale jumps as in §3. This contradicts the required equality.

For the uniform radius (1), split at $M=D^{1/8}$. Below this use §3 with $\eta=1/10$, above it use §4 and this section with $\kappa=1/8$ and $R\sqrt M>D^{3/4}$.

Finally, if $q>11$, $E=1$ and $H>12$ the [coefficient-independent tests](neighbor-compression.md#2-why-the-criterion-works-for-arbitrary-coefficients) require the 60 classes, provided $Q$ is odd or $8\mid Q^{n/\operatorname{rad}(n)}$. The remaining even cases here have $Q\equiv4\bmod8$ with squarefree $n$, or $Q\equiv2\bmod4$ with $n$ four times an odd squarefree number. They already give witnesses by the [factor-of-four proof](four-complex.md). If $H\le12$ then $M\le12$ and §3 gives $L>D^{1-\varepsilon}$ for large $D$ by taking $\eta<\varepsilon$.

For an explicit family at every exponent, see [the two-multiplier criterion](two-multipliers.md).

The [crossing audit](audit_power_centers.py) and [additional checks](audit_retained.py) concern finite identities. The limiting arguments and reciprocity are paper proofs. The [frequency obstruction](farey-obstruction.md) explains why the change of conductor is useful. No claim of priority or complete formal verification is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics and verification.
