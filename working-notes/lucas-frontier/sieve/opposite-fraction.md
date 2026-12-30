# A fraction of opposite parity at the half endpoint

**Proof draft for review.** Let $P,Q$ be coprime nonzero integers, $Q\equiv2\bmod4$, $P^2<4Q$, and $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness at $n$ is a prime outside $P^2-4Q$ dividing $U_n$ to odd order and dividing no earlier positive-index term.

Write $m=Mq$ for the product of the distinct odd primes dividing $n$, with $q$ the largest and $M\ge5$. Exclude $n=m,2m,4m$. Suppose there is no witness and $q$ has odd valuation in the homogeneous cyclotomic factor at $n$. Then $q\equiv\pm1\bmod M$, so $q>M$. Use the [folded cutoff](separated-signs.md#2-a-short-sum-of-interval-indicators) $K$ and write $h=(m-1)/2$ and $X=2(h-K)-1$.

**Claim.** Fix a bound $k$ on the number of distinct odd primes and fix $0<\delta<1$. For sufficiently large $m$,
$$
                 X>(1-\delta)\sqrt{2}\,m^{3/4}.
$$
If $M\ge m^\kappa$ for any fixed $\kappa>0$ we get $X>(1-\delta)\sqrt{2}\,q\sqrt M$ for sufficiently large $m$ depending also on $\kappa$. The [old bound](rough-lift.md) for $m=pq$ was $m^{2/3-\eta}$ for fixed $\eta>0$. Its extension to more primes depended on the smallest prime. Here even fixed small primes are allowed.

## 1. Why compare an integer with a fraction?

On the units modulo $m$ up to sign, let $A(u)$ be the parity of the number of points of the prefix through $K$ carried back into it by $u$. By the [inertia law](inertia-overlap.md), constant cutoffs are impossible, and multipliers agreeing modulo $M$ outside $\pm1$ have equal $A$. Complementing preserves the parity since the group has even size. Multiplying the complement by $-2$ also preserves it. The resulting list consists of odd positive integers through $X$ coprime to $m$.

Take an odd unit $s$ outside $\pm1\bmod M$. Choose a positive unit $b$ with $a=bs-M>0$ also a unit, so $a/b$ agrees with $s$ modulo $M$. Suppose
$$
                  (s+1)X<2m,\qquad (a+b)X<m.
$$
For list entries $x,y$, the congruence $sx\equiv\pm y\bmod m$ forces $sx=y$. Indeed $sx-y$ and $sx+y$ are even, so any nonzero multiple of the odd modulus in either expression has magnitude at least $2m$. This factor of two improves the final constant. Thus $A(s)$ is the parity of the number of odd units through $X/s$. But $ax\equiv\pm by\bmod m$ would force $ax=by$, impossible because $a,b$ have opposite parity. **Finding an odd count suffices.**

![At m = 689 and X = 29 the integer 5 gives three hits while 2/3 gives none.](opposite-fraction.svg)

This example uses a hypothetical cutoff. The contradiction rules it out in the stated branch.

## 2. Choosing the fraction close to the size limit

Assume $M\ge m^\kappa$ and $X\le(1-\delta)\sqrt{2}\,q\sqrt M$ along an unbounded sequence. Then $X\le m^{1-\kappa/3}$, so [the previous endpoint estimate](lower-overlap.md#4-a-uniform-consequence-at-both-ends) gives $X\ge q$. Put $N=\sqrt M$. Thus $X/N\to\infty$ and $X$ is at most a fixed power of $N$.

If $X/M$ stays bounded along a subsequence, choose an odd unit $N<s<2N$ giving an odd count by the [counting lemma](power-gap.md#2-counting-lemma). There is a $b$ prime to $M$ in $(M/s,M/s+J]$ with $J=2\cdot4^k$, since inclusion-exclusion gives at least $J/2^k-2^k$ choices. Then $a,b=O_k(N)$ are prime to $M$ and less than $q$. Both size conditions hold since $NX=O(M^{3/2})=o(m)$. This contradicts §1.

We may therefore assume $X/M\to\infty$. Put $\rho=\delta/10$. Seek
$$
      \sqrt{2}N<s<(1+\rho)\sqrt{2}N,\qquad b=\lceil M/s\rceil,\qquad
                         0<b-M/s<\rho .
$$
Then $0<a<\rho s$ and $a+b\le(1+3\rho)N/\sqrt{2}$ and $s+1\le(1+3\rho)\sqrt{2}N$ eventually, since $b<N/\sqrt{2}+1$. This suffices since $(1+3\rho)(1-\delta)<1$. In both cases $1<s<M-1$ eventually.

Pass to a subsequence on which every prime in $2m$ is fixed or tends to infinity. Let $A_0$ be the product of the fixed primes, including two. Take $s\equiv1\bmod A_0$ and require $M/s$ modulo $2A_0$ to lie in $(1-\rho,1)$. This also gives $b\equiv1\bmod A_0$. Each growing prime rules out $o(N)$ choices for $s$ or $b$, since each value of $b$ occurs $O(1)$ times by the derivative of $M/s$. Once $s,b$ are units, so is $a$ by reduction modulo $M$ and size at $q$.

It remains to obtain a positive proportion satisfying both the interval condition and the odd count. By [inclusion-exclusion](power-gap.md#the-coprimality-filter) the parity is
$$
              \sum_{e\mid 2m/A_0} f(X/(es))\pmod2 ,
$$
where $f(t)$ counts positive integers through $t$ coprime to $A_0$ modulo two. It has period $2A_0$ and takes both values on open intervals. Pass to limits of $X/(eN)$. For bounded limits make the corresponding bits constant by shrinking to a fixed open subinterval of $s/N$ away from the finitely many jumps.

The remaining arguments and $M/s$ are individually uniform modulo $2A_0$ in the limit by [reciprocal differencing](power-gap.md#reciprocal-phases). In every joint limit $X/s$ is independent of all the other coordinates together. Indeed each fixed Fourier combination using it has numerator
$$
         h_1 X+\sum_{e>1} h_e X/e+h_0 M\sim h_1 X
                    \qquad(h_1\ne0),
$$
since $M=o(X)$ and each $e>1$ grows. Thus the same estimate gives cancellation. The jump sets have limiting measure zero by marginal uniformity. The ceiling interval has positive probability and the independent main bit takes both values with positive probability. This proves the required existence after the $o(N)$ deletions, a contradiction.

Finally, without a lower bound on $M$, a violation at $(1-\delta)\sqrt{2}\,m^{3/4}$ would give $X\ge q$ by the same endpoint estimate. Hence $M\ge m^{1/4}/\sqrt{2}\ge m^{1/5}$ and the stronger result applies, since $q\sqrt M>m^{3/4}$. In fact the uniform constant can be improved to $2^{3/4}$ in place of $\sqrt{2}$. For any putative violation at $(1-\delta)2^{3/4}m^{3/4}$ one still has $M\ge m^{1/5}$ eventually. Since $q$ and $M$ are odd, $q\equiv\pm1\bmod M$ gives $q\ge2M-1$. Use the stronger bound with loss $\delta/2$ and $q\sqrt M=m^{3/4}(q/M)^{1/4}$.

## 3. What the argument buys, and where it stops

**Five neighborhoods.** Keep the coefficient, index and bounded prime count assumptions, now without supposing anything about $q$ in the cyclotomic factor. For all sufficiently large $m$ a witness exists if
$$
           \min_{c\in\{0,1/6,1/4,1/3,1/2\}} |K-cm|\le10^{-6}m^{3/4}.
$$
For odd valuation use §2 with $\delta=1/2$, the [zero endpoint](cross-gaps.md) and the [three shifted comparisons](shifted-centers.md). For even valuation all overlaps must vanish by [reciprocity](inertia-overlap.md#1-pair-one-difference-with-the-original-element). Use the [endpoint](power-gap.md) and [interior](third-cutoff.md) estimates with $\varepsilon=1/8$ and the [constant cutoff exclusion](separated-signs.md#3-why-these-two-cutoffs-suffice). These neighborhoods shrink as fractions of the full interval. Many cutoffs remain untreated.

**Larger neighborhoods from a residue test.** Fix $0<\varepsilon<1$. For all sufficiently large $m$ the same five-center assertion holds with radius $m^{1-\varepsilon}$ if $q$ fails any one of the following tests
$$
             q\equiv\pm1\bmod 8,\qquad
              (3/q)=(5/q)=(7/q)=(11/q)=1 .
$$
Here the symbols denote Legendre symbols. This applies even if some odd primes occur just once. Among reduced classes modulo 9240 only 60 of 1920 pass all tests. This class count is unrelated to the proportion of actual failures.

Indeed the even-valuation arguments above already give the larger radius (take $\varepsilon/2$ to absorb endpoint rounding). In the odd-valuation case put $H=n/q^{v_q(n)}$. First take $H>12$. Under failure the [order argument](separated-signs.md#1-just-one-possible-old-prime) forces $C_n=\pm q z^2$ with $q$ having first index $H$. Put $r=\operatorname{rad}(n)$ and $t=n/r$. The exclusions ensure $t\ge3$, so $C_n=\Phi_r(\alpha^t,\beta^t)\equiv1\bmod8$ by the odd and even 2-adic roots. The [return calculation](return-filter.md#2-the-four-tests) now applies directly. Indeed $C_n=q^*z^2$, and every prime dividing $-\Delta$ sees a nonzero square because $\Phi_n(1,1)=1$ and the two roots coincide there. Thus $(-\Delta/q)=1$ by reciprocity, so $H\mid q-(-1)^{(q-1)/2}$. The four tests follow, a contradiction.

If $H\le12$, then $M\le12$ and $q\ge m/12$. The [previous endpoint estimate](lower-overlap.md#4-a-uniform-consequence-at-both-ends) and [shifted comparisons](shifted-centers.md) already give both endpoint and all three interior gaps at this radius for large $m$. For the half endpoint use $X=2(h-K)-1$ and take the endpoint exponent loss smaller than $\varepsilon$.

**Limitation.** Two distinct positive fractions $a/b,c/d$ agreeing up to sign modulo $M$ have a nonzero multiple of $M$ among $ad-bc,ad+bc$. Hence $(a+b)(c+d)>M$. Requiring $(a+b)X<m$ for the opposite-parity pair and $(c+d)X<2m$ for the odd pair forces $X<\sqrt{2}\,q\sqrt M$. The leading constant in §2 approaches the limit of this particular comparison. To go further one could count hits at nonzero multiples of $m$, or exploit identities among several overlaps. A [separate obstruction](barrier.md) concerns pointwise cancellation in a different lifting method.

The [finite audit](audit_opposite_fraction.py) tests both predictions on the original prefix. [Lean](OppositeFraction.lean) checks the integer test through $2m$ (strictly), the fraction construction, exclusion of hits and size obstruction for opposite parity versus odd pairs. Run `bash verify_opposite_fraction.sh` for the [axiom report](opposite-fraction-lean.txt). The reciprocity, distribution and Lucas deductions remain paper proofs. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics and verification.
