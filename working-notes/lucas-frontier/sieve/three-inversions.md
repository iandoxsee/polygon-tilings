# Three inversions detect a short margin

**Proof draft for independent review.** Let $p$ be an odd prime, $0\le A\le B<p$, $S=(A,B]$, $w=B-A$, $C=p-1-B$. Assume the directed counts
$$
 N_S(t)=\#\{x<y:\ x,y\in S,\quad y\equiv tx\bmod p\}
$$
have constant parity for $t\ne0,1$ modulo $p$. In the [two-prime returning case](directed-gap.md) use the ordered endpoints of $J,T$ as there.

**Claim.** Fix $0<\varepsilon<1/6$. For all sufficiently large $p$, if $w\ge2$ and $A+C\ge2$, then
$$
                         \min(A,w,C)>p^{1-\varepsilon}.
$$
[Previously](directed-inverse.md) the exponent before subtracting $\varepsilon$ was one for the width and the larger margin, but only $1/6$ for the smaller margin. This does not exclude three large pieces, including intervals with one endpoint near the midpoint.

The key is to use the same inversion at three adjacent arguments. We get an ordinary moving floor, plus the cost of crossing the far endpoint. Only the midpoint can force crossings at every adjacent pair of denominators. There one more reciprocal phase separates the counts.

![Two unit shifts compare the images on either side of one inversion pair](three-inversions.svg)

## 1. Tracking the crossings

Suppose the claim fails along a sequence of unbounded primes. Reflect by negation if necessary, which inverts directed ratios. By the [earlier bounds](directed-inverse.md), for $\eta=\varepsilon/10$ we may assume
$$
             p^{1/6-\eta}<A\le p^{1-\varepsilon},
             \qquad w,C>p^{1-\eta}.
$$
Take $N=\lfloor p^{\varepsilon/10}\rfloor$, $N\le c\le2N$, $b=c+1$. In particular $(b+1)A<B$, $cA<C$ and $A/N^3\to\infty$.

For $t$ modulo $p$ put
$$
 F(t)=\#\{1\le i\le A:\ A<(it\bmod p)\le B\},
 \qquad U(t)=\#\{1\le i\le A:\ (it\bmod p)\le B<(it\bmod p)+i\}.
$$
All residues are least nonnegative. Write $x=1/b$, $y=-1/c$ in the field. The [shifted inversion](directed-inverse.md#1-the-new-symmetry) gives, modulo two,
$$
 F(x)=F(y),\qquad F(x+1)=F(b+1)=A-\lfloor A/(b+1)\rfloor,
 \qquad F(y+1)=F(-(c-1))=0 .
$$
Shifting the multiplier by one moves each image forward by $i$. A wrap lands at most at $A$. For $x$, the only images starting at or below $A$ occur when $b\mid i$, since the other images are at least $p/b>A$. The starting image $i/b$ then moves to $(b+1)i/b$. For $y$ every image is at least $(p-A)/c>A$. Consequently
$$
 F(x+1)-F(x)=\lfloor A/b\rfloor-\lfloor A/(b+1)\rfloor-U(x),
 \qquad F(y+1)-F(y)=-U(y).
$$
Combining gives the necessary parity
$$
                    A-\lfloor A/b\rfloor=U(x)+U(y)\pmod2.             \tag{1}
$$
The two crossing counts vanish if each of $bB/p,cB/p$ has distance greater than $(b+1)A/p$ from the nearest integer. Indeed the images have form $(kp+i)/b$ and $(kp-i)/c$ respectively.

## 2. Only one limiting slope needs attention

Pass to a subsequence with $\beta=B/p\to\beta_0$. Except in the midpoint case below, a fixed progression of $c$ on some fixed open subinterval of $1<c/N<2$ has both distances large enough, after discarding at most $o(N)$ terms.

For irrational $\beta_0$ both sequences $c\beta,b\beta$ are individually uniformly distributed modulo one by geometric summation at each fixed nonzero frequency. This also holds for rational $\beta_0$ when $N|\beta-\beta_0|\to\infty$, since even the resonant frequencies have normalized sum $O(1/(N|\beta-\beta_0|))$. The forbidden distances tend to zero.

Otherwise take $\beta_0$ rational of reduced denominator $d$ and pass to a subsequence with $N(\beta-\beta_0)\to H$ finite. On $c\equiv1\bmod d$ the limiting phases modulo one at $z=c/N$ are $\beta_0+Hz,2\beta_0+Hz$. If $H\ne0$, choose a subinterval away from the finitely many integral values. If $H=0$ and $d\ge3$, neither is integral. For $H=0$ and $d=1$, the distances are $c\min(\beta,1-\beta)$ and $b\min(\beta,1-\beta)$, large enough since $B,C\gg A$ with ratios tending to infinity.

In all these cases the [reciprocal phase estimate](power-gap.md#reciprocal-phases) gives both parities of $\lfloor A/b\rfloor$ with positive limiting proportions on that progression and subinterval. Indeed $A/N\to\infty$ and $A$ is bounded by a fixed power of $N$. This contradicts (1).

## 3. Exact midpoint correction

There remains $N|\beta-1/2|\to0$. Use even $c$, so $b$ is odd. Then $U(x)=0$. The only possible crossing for $y$ comes from $k=c/2$ in $(kp-i)/c$. Thus $i=cj/2$ with $j$ positive odd and the image moves from $(p-j)/2$ to $(p+(c-1)j)/2$. Put $D=2B-p$. Then
$$
 U(y)=\#\{j\text{ positive odd}:\ j\le2A/c,\quad -j\le D<(c-1)j\}
      =\max(0,V-W),
$$
where
$$
 V=\left\lfloor A/c+1/2\right\rfloor,\qquad
 W=\begin{cases}
 (-D-1)/2 & D<0,\\
 \lfloor D/(2(c-1))+1/2\rfloor & D>0.
 \end{cases}
$$
For each $p$ the unfloored difference changes sign at most once over $c>1$, by clearing the positive denominators. After taking a subsequence and restricting to a fixed subinterval in $c/N$, we may therefore take the maximum consistently as zero or $V-W$. The former is impossible by (1) as before. In the latter case $D>0$ implies $D/2\le A$.

## 4. The last phase cannot be cancelled

Set $X=A/(c+1)$ and $Y=A/c$. If $D>0$ also put $Z=D/(2(c-1))$, otherwise take $Z=0$. Work modulo two on each coordinate. The coordinate $X$ is uniform and independent of $(Y,Z)$ in every subsequential limiting distribution on the chosen even progression. Here is a justification including possible rational dependence of $D/(2A)$.

For fixed integer frequencies $u,v,w'$ with $u\ne0$, let $E=\max(D,0)/2$ and
$$
 T=\max\left(\frac{|(u+v)A+w'E|}{N},
              \frac{|-uA+w'E|}{N^2},
              \frac{A}{N^3}\right).
$$
Then $T\to\infty$ and is bounded by a fixed power of $N$. As a function of $z=c/N$ the phase $(uX+vY+w'Z)/(2T)$ converges along further subsequences with all derivatives to a **nonzero** combination of $1/z,1/z^2,1/z^3$. Expand the three fractions through order $N^{-3}$, with remainder $O(A/N^4)$ before normalization, also for each fixed derivative. The numerator of the third coefficient is $uA+w'E$. If $A/N^3$ dominates and the second normalized coefficient tends to zero, $w'E/A\to u$, so the third coefficient survives.

For clarity, the [reciprocal differencing proof](directed-gap.md#3-above-the-square-root-scale) applies to this smooth limit. Choose a fixed integer $l$ above the polynomial growth exponent of $T$, and an even shift $h\sim NT^{-1/l}$. Then $h\to\infty$ and $h=o(N)$. Difference $l$ times with fixed multiples $j_i h$ of the shift. By the integral formula for finite differences the final phases converge uniformly to the $l$th derivative of the limiting function times $\prod j_i$. The resulting integral tends to zero with this product by removing small neighborhoods of the finitely many stationary points and changing variables. Averaging $1\le j_i\le L$ and letting $L\to\infty$ in the iterated van der Corput inequality proves vanishing at every frequency with $u\ne0$. This gives the asserted independence.

The marginal of $Y$ is uniform by the ordinary reciprocal estimate. When $D>0$ the same holds for $Z$ if $E/N\to\infty$. If $E/N$ has a finite limit, choose a smaller subinterval away from the finitely many half-integral jumps of the limiting function $(\lim E/N)/z$, so $W$ is fixed. For $D<0$ its parity can be fixed by taking a subsequence. Hence both parities of $\lfloor X\rfloor+V-W$ occur, since the floor parity of $X$ is fair and independent and the relevant discontinuities have limiting measure zero. This contradicts (1).

The [finite audit](audit_three_inversions.py) checks 50,991 exact identities with the three inversion discrepancies retained, including 1,326 midpoint corrections. It does not verify the asymptotic argument. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.

[Lean](ThreeInversions.lean) verifies the implication locating a crossing at the midpoint under the displayed separation inequalities.
