# A power gap at the far end without a doubling condition

**Proof draft for independent review.** Assume the [returning-prime hypotheses](lower-overlap.md). Thus the Lucas coefficients are coprime, $Q\equiv2\bmod4$, the roots nonreal, $m=Mq$ the odd radical with largest prime $q$, $M\ge5$, and the index outside $m,2m,4m$. Suppose a witness is absent and $q$ has odd valuation in the cyclotomic factor. Write $B$ for the least prime factor of $M$ and
$$
 X=m-2K-2,\quad Y=M-2\lfloor K/q\rfloor-2,\quad
 Z=M-2\min(K\bmod M,M-1-(K\bmod M))-2.
$$
Fix $\kappa,\eta>0$ and suppose $B\ge m^\kappa$. For all sufficiently large $m$ in terms of these parameters,
$$
 Y>m^{-\eta}\min(B^{1/2},M^{1/3}),\qquad X\ge qY.             \tag{1}
$$
If $M=p$ is prime, taking a smaller loss in (1) and using $p\ge m^\kappa$ gives
$$
                  Y>p^{1/3-\eta},\qquad X>q\,p^{1/3-\eta}.     \tag{2}
$$
In particular for $m=pq$ with $p<q\le p^C$ for any fixed $C$, (2) applies. There is no condition on the exponents beyond the stated exclusions. The older bound near this end was $X\ge q$, $Y\ge1$, together with restrictions on the second cutoff $Z$. The new bounds are independent of $Z$. They do not give the desired $X>m^{1-\eta}$.

**No relative size restriction for two primes.** For every fixed $\eta>0$ and sufficiently large $m=pq$ with $5\le p<q$, even without a bound on $q$ in terms of $p$, we obtain
$$
                           X>m^{2/3-\eta}.
$$
Indeed if this failed the [bounded-support endpoint estimate](lower-overlap.md#4-a-uniform-consequence-at-both-ends) would give $q\le X$ and hence $p\ge m^{1/3}$. Apply (2) with $\kappa=1/3$ and a smaller loss, using $qp^{1/3}=m/p^{2/3}\ge m^{2/3}$. The constant cutoffs themselves violate [the inertia law](inertia-overlap.md) at $E=1$ since the overlap of a constant word cannot change. The bound concerns the distance from the half endpoint, not the index of the last missing witness.

**A test without knowing the old valuation.** In the same nonreal coefficient class, take $n=2^c p^a q^b$, $5\le p<q$ primes, $a,b\ge1$, $c\ge0$, outside $m,2m,4m$ as above. Compute $K$ by the [sign fold](separated-signs.md#2-a-short-sum-of-interval-indicators) and put $h=(m-1)/2$. For each fixed $\eta>0$ and all sufficiently large $m=pq$, there is a witness if
$$
                K\le m^{1-\eta}\qquad\text{or}\qquad h-K\le m^{2/3-\eta}.
$$
Here a witness means a prime outside $P^2-4Q$ first dividing the Lucas sequence at $n$, with odd valuation there. This test requires neither an inversion hypothesis nor a size comparison between the primes.

Indeed, with odd old valuation use [the zero-end triangle](cross-gaps.md) and the new half-end bound above with loss $\eta/2$, since $X=2(h-K)-1$. With even old valuation, a missing witness gives [zero overlap everywhere](inertia-overlap.md#1-pair-one-difference-with-the-original-element), contrary to the [earlier interval theorem](power-gap.md) for either endpoint neighborhood when $0<K<h$. The two constant cutoffs are ruled out by [the constant-sign argument](separated-signs.md#3-why-these-two-cutoffs-suffice), which needs no inversion once the sign is constant. This corollary depends on the cited proof drafts.


**Why it works.** The [previous argument](moving-lifts.md) used powers of two because odd list positions are always invertible modulo them. On a short list, we can use any multiplier whose odd prime factors exceed the length parameter $Y$. We choose twice a prime in a prescribed interval and residue class. The prime can divide both entries of a comparison, which would defeat a naive size estimate. We arrange that on exactly those paths the only small slopes that could matter have three possible normalized values. A choice between two progressions avoids them all. The cube root comes from multiplying three scales, the test point, the multiplier and the list length.

![An auxiliary factor coprime to every odd position through 9](rough-lift.svg)

## 1. A scale with room to spare

It suffices to treat arbitrarily small fixed $\eta>0$. Set $U=m^{-\eta/2}\min(B^{1/2},M^{1/3})$ and $N=U$. Take $\eta<\kappa/20$ and $\kappa<1/2$, weakening the lower bound on $B$ if necessary. Suppose the proposed lower bound on $Y$ fails along an unbounded sequence. By division into $q$-blocks,
$$
                 qY\le X<q(Y+2).
$$
Thus $X/m\le (Y+2)/M$ is polynomially small. By the [endpoint estimates](lower-overlap.md#4-a-uniform-consequence-at-both-ends) and the constant-prefix exclusion we have $X\ge q$ and $Y\ge1$ eventually. Indeed $Y$ is odd and $Y\le-1$ would give $X<q$. The support size is bounded by $1/\kappa$.

Write $S\prec T$ for $S/T=O(m^{-c})$ with some fixed $c>0$. We have $Y\prec U$. Also $U^2\prec B$ and $U^3\prec M$. All margins in these inequalities and the lower bound on $\log U/\log m$ are fixed positive numbers. Below, choose $\xi>0$ smaller than one hundredth of all these margins.

By [filtered descent](filtered-descent.md), with approximation exponent $\xi$ (reduce it if necessary), there is a reduced fraction $\beta=r/d$ such that
$$
            0<r<d\le m^\xi,\quad r\text{ odd},\qquad
               |Z/M-\beta|\le m^\xi Y/M.
$$
Write $d=gf$ with $g$ a power of two and $f$ odd. There is no other restriction on $f$.

## 2. Choose a multiplier the list cannot see

For $f=1$ or $3$ we can use the [previous theorem](moving-lifts.md) directly. Indeed $X/m$ and the approximation error are at most $m^{-\kappa/3}$ for small enough $\xi$, and we take $\xi$ smaller than the corresponding denominator exponent there. Assume $f>3$.

Choose $k=2$ unless $f$ divides $2g-1$ or $2g+1$, in which case choose $k=1$. Put $C=kg$. Then $C$ is even and $f$ divides neither $C-1$ nor $C+1$. Indeed the second choice requires $g>1$, and a simultaneous divisibility for both choices would force $f$ to divide 1 or 3.

Take $x=U m^{-14\xi}$. Choose a prime $R$ with
$$
          x/4<R\le x,\qquad R\equiv1\bmod 2C,\qquad 2R\equiv1\bmod f .
$$
These specify a reduced class modulo $2Cf=2kd$. In particular $R>Y$ and $R$ exceeds $g^4$ by a growing power of $m$. Put $H=2R$. Then $H\equiv1\bmod f$ and every odd position through $Y$ is coprime to $H$.

**Prime-distribution input.** For sufficiently small absolute $\delta>0$ every reduced class modulo $l\le x^\delta$ contains a prime in $(x/4,x]$ for large $x$. We decrease $\xi$ to put $2kd$ in this range. For clarity, apply [Thorner and Zaman, Theorem 1.4](https://arxiv.org/abs/1803.02823v3) to the cyclotomic field of conductor dividing $l$ generated by the $l$th roots of unity, with the full abelian group and base field $\mathbb Q$. The maximum character conductor is at most $l$. At both arguments their relative error is below $1/10$ on choosing $\delta$ sufficiently small, and the size hypothesis is met. Fixed small moduli can also be handled by the prime number theorem in progressions. The main term apart from $1/\varphi(l)$ is $\operatorname{Li}(x)-\theta\operatorname{Li}(x^\beta)$ with the second term omitted if there is no exceptional zero. For $\theta=1$ the difference is $\int_\beta^1 x^u\,du/u$, so the value at $x/4$ is at most half the value at $x$ since $\beta>1/2$. For $\theta=0,-1$ the ratio is at most $2\operatorname{Li}(x/4)/\operatorname{Li}(x)<0.6$ eventually. Thus subtraction gives a positive count even in the presence of an exceptional zero. A least-prime estimate alone would not give the lower cutoff.

## 3. Lift and fold

Take
$$
 W=4d g^2 H,\qquad N\le t\le2N,\quad s=t+2d,\qquad
 t\equiv1\bmod W/R,\qquad
 t\equiv\begin{cases}0&k=1,\\-d&k=2\end{cases}\pmod R .
$$
This is one progression modulo $W\ll U m^{-11\xi}$. Put $L_*=gH$. Here $t$ and $s$ are both $1\bmod 2d$. The maximum argument is $O(N L_*)$ as justified below, and
$$
        d\,N L_* m^\xi (Y+2)/M=o(1)
$$
by §1. All positive arguments are below $B$ by $U^2\prec B$, hence units modulo $m$. The size estimate also ensures no wrap in the upper list, since $X/m\le(Y+2)/M$. Distinct positive arguments are separated modulo sign at $M$ since their sum is less than $M$. In particular $s,t$ are coprime and their mixed counts sum modulo two to
$$
                   P(t)=\#\{1\le i\le X/s:(i,2m)=1\}.        \tag{3}
$$
For distinct opposite-parity arguments the corresponding mixed counts agree. See [the exact comparisons](moving-lifts.md#1-a-progression-of-test-points). Each count with numerator $a'$ and denominator $b'$ tests odd $y\le Y$ prime to $M$ by
$$
 |z+a'y/M|_{2b'}\le b'Z/M,\qquad zM\equiv b'-a'y\bmod 2b',
$$
where bars denote distance to a multiple. We may use $|z|_{2b'}<b'r/d$ unless equality occurs, by the displayed size estimate.

For $(b,v)=(t,s),(s,t)$ use [the lifting identity](moving-lifts.md#2-lifts-and-folds) for this strict count. At each dyadic $L<g$ use $\lambda=L$. If $f>1$ finish with $L=gH,\lambda=g$. For $L=1$ take $(a',b')=(2d\lambda,b)$ and otherwise
$$
             (a',b')=((2j+1)b+\lambda(v-b),Lb),\quad 0\le j<L .
$$
The only change to the synthesis is that the final $L$ need not be a power of two. The step $-2by/M$ still cycles through all $L$ lifts modulo $2Lb$ because $(y,L)=1$ by §2. Also $|Hr/f|_2=1-|r/f|_2$ for $f>1$, by parity and $H\equiv1\bmod f$. The original and lifted tests have no ties since $d\nmid Lb$ at every level and $b\equiv1\bmod d$. This expresses (3) as a sum of strict counts for opposite-parity pairs and a fixed bit.

Fold the numerator modulo twice the denominator up to sign, which preserves the strict count. Swap entries using the exact comparison. To justify every swap we check sizes and ties. Treat the arguments as affine forms in $b$. After the first fold their slopes are $L,u$ with $0<u<L$ odd for $L>1$. Fold a larger slope $v_0$ by the nearest even multiple of the smaller $s_0$, change sign if necessary and swap to continue. A tie between nearest multiples is impossible by opposite parity. The positive slopes strictly decrease. The actual affine entries are still of opposite parity because all offsets are multiples of $2d$ and $b$ is odd. At $L=1$ we already have a constant and a slope one.

Each adjacent pair has absolute determinant $\Delta=2d\lambda L\le W/2$. For positive slopes the ratios of offset to slope differ by $\Delta/(v_0s_0)$. Since $1/(v_0s_0)\le1/s_0-1/v_0$, the total drift is at most $\Delta$. Starting from $Lb$, every positive-slope form therefore lies between $N/2$ and $O(NL_*)$, with sign determined by its slope. Opposite parity of the actual entries is preserved. At the terminal step the remaining positive slope is $h=(u,L)$, possibly greater than one. The constant entry has magnitude $\Delta/h$, a multiple of $2d$ since $h\mid L$. This remains true with $h=1$ at $L=1$. Put the constant in the denominator. The terminal strict count is fixed on the progression because $2\Delta\mid W$.

## 4. Why there are no ties

The constant denominator cannot tie since the residue is odd and the threshold is even. Suppose the varying denominator $b'$ with numerator $a'$ ties. Write $z$ for the integer residue in the test. Then $dz=\pm b'r$ for a signed representative. Since $z$ is odd by opposite parity, $b'/d$ must be an odd integer. As $b'$ is congruent to its slope modulo $2d$ (both $s,t$ are $1\bmod 2d$), this slope must be an **odd multiple of $d$**.

Also $b'\mid d a'y$ by the defining congruence. Taking the determinant with the slopes gives
$$
                   b'\mid\Delta d y,\qquad
                  0<\Delta d y\ll m^{4\xi}RY\prec RN .
$$
At the levels $L<g$ the right side can be bounded by $O(m^{4\xi}Y)\prec N$, impossible. At the final level, a slope at least $R/2$ is impossible since $b'\ge RN/4$. And $R\mid b'$, since otherwise one can cancel $R$ from $\Delta$ and again obtain $b'\prec N$. The tie then gives $R\mid z$, whence $R\mid a'$ since $R>Y$.

**The exceptional paths.** Both entries are divisible by $R$. All folds and swaps are invertible integer operations, so this already holds for the initial lifted pair. Its numerator is
$$
                     (2j+1)b+g(v-b).
$$
For $k=1$, $b=t$ is impossible and $b=s$ gives $2j+1\equiv g\bmod R$. For $k=2$, either choice gives $2j+1\equiv2g\bmod R$. Thus after the initial fold the slopes are
$$
                 2gR,\qquad j_0 R\pm C,\qquad 0<j_0<2g,\quad j_0\text{ odd}.
$$
This uses that $C$ is even. We explain the size and parity of the first small slope reached.

Run the same nearest-even algorithm first on $(2g,j_0)$, which ends at $(1,0)$. Each row expressing a current slope in terms of the initial two has second coefficient of absolute value at most $2g$. Indeed, for current slopes $v_0>s_0>0$ write $2g=A v_0+B' s_0$ using the first row of the inverse matrix. Its determinant is $\pm1$ and $A>|B'|$ from the initial $(1,0)$ and the update $(A,B')\mapsto(2aA+B',\pm A)$ at an even quotient $2a\ge2$. Thus $A\le2g$ by $v_0-s_0\ge1$, and the second column of the forward matrix has magnitudes $|B'|,A$. At the final zero the coefficient has magnitude $2g$ by primitivity.

Multiplying the initial pair by $R$ and perturbing the second entry by $\pm C$ therefore perturbs each resulting slope by at most $2gC$. All quotient choices persist since the distance from the larger entry to any odd multiple of the smaller was at least one before scaling, and relevant multiples are at most $2g+1$ with perturbation $O(g^3)=o(R)$. Signs persist until the zero, where we take the absolute value. Up to that point all nonzero original slopes give slopes at least $R/2$. Instead of the zero we get
$$
             V=2gC,\qquad\text{preceded by } R+D'C\quad(D'\text{ odd}),
$$
since the coefficient of $j_0$ in the original final 1 is odd. Folding that preceding slope gives a pair $(V,u)$ with $0<u<V$, $u\equiv C\pm1\bmod 2C$ by the choice of $R$. Since $V$ is a power of two and $u$ odd, they are coprime.

**Three values.** $V$ is not an odd multiple of $d$. In the path starting at $(V,u)$ suppose some smaller slope is $s_0=g b_0$ with $b_0$ odd. With preceding slope $v_0$ write
$$
 V=A v_0+B' s_0,\quad A>|B'|,\qquad s_0\equiv\pm A u\bmod V
$$
by the same matrix calculation. Coprimality of the slopes gives $A=g a_0$. Reducing after division by $g$ shows $a_0$ odd and $b_0\equiv C\pm a_0\bmod 2C$. Also $(a_0,b_0)=1$, since any common prime divides $2C$. We have
$$
 2C=a_0(v_0-s_0)+(A+B')b_0.
$$
Both coefficients are positive odd integers, since $v_0,s_0$ have opposite parity and the primitive row $(A,B')$ cannot have both entries odd when $V$ is even. Thus $a_0+b_0\le2C$. The congruence leaves $a_0+b_0=C$ or $|a_0-b_0|=C$. If unequal, the larger variable must have coefficient 1, since otherwise the sum exceeds $2C$. Substituting shows the smaller divides the larger and hence equals 1. If equal both are 1. Consequently
$$
                       b_0\in\{1,C-1,C+1\}.
$$
None is divisible by $f$, contradicting the required odd multiple of $d$. This rules out every tie. All strict counts in (3) are therefore constant on the progression.

## 5. The upper count changes

In (3) use inclusion-exclusion over divisors $e$ of $m$. Each term is the count of positive odd integers through $X/(es)$, a periodic parity of period four. The leading argument $X/s$ grows, since $X\ge q>M$ and $N=U\prec M$. Also $N/W$ grows at least as a fixed positive power of $m$ and $X\le m$. Thus the [reciprocal estimate](power-gap.md#reciprocal-phases) works in the progression variable $j=(t-t_0)/W$, with scale $N/W$ and denominator $j+(t_0+2d)/W$ for the least positive representative $t_0$. The bounded shift does not affect the derivative estimates.

In detail, pass to subsequences fixing the number of terms and the limits of $X/(eN)$, allowing infinity. Bounded scales give constant parities on a smaller fixed open interval of $t/N$ away from jumps. Growing scales give individually uniform coordinates by the reciprocal estimate. The leading coordinate is independent of the rest in every joint limit, since any fixed Fourier combination involving it has numerator asymptotic to a nonzero constant times $X$ before division by $W$. All other divisors grow. Thus both leading parities occur with positive limiting proportions after adding the other counts. This contradicts constancy.

[Lean verification and remaining assumptions](lift-theorem.md) now covers the no-tie proof, termination, the final lifted level under an exact comparison input, and the conditional two-thirds deduction. For the early transition the [formal determinant argument](PerturbLift.lean) gives the explicit sufficient condition $R>8gC$ in place of the cubic error estimate above. The [audit](audit_rough_lift.py) checks integer instances independently. The complete short-list bound and its Lucas application still require paper arguments.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
