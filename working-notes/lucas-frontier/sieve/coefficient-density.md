# Squareful indices for almost all coefficients

**Proof draft for review.** Fix $0<\epsilon<1$. Take coprime nonzero integers in the box
$$
 |P|\le B,\qquad |Q|\le B^2,
$$
excluding torsion root ratios for $X^2-PX+Q$. This scaling gives both terms of the discriminant comparable size. Put $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness first divides the sequence at the indicated positive index, avoids $P^2-4Q$, and occurs with odd valuation.

Put $m=\operatorname{rad}(n)$, $t=n/m$ and $d=\varphi(m)$. For all sufficiently large $B$, apart from $O_\epsilon(B^3(\log B)^{-\epsilon/120})$ coefficient pairs, we obtain the following conclusions **simultaneously** for
$$
 n\ge13,\quad m>2,\qquad t\ge\frac{d}{(\log B)^{1-\epsilon}}. \tag{1}
$$
Here and below $\log$ is natural unless indicated.

* **Both signs of the discriminant.** The homogeneous cyclotomic factor $C_n=\Phi_n(\alpha,\beta)$ is not a square in the root field.
* **Real roots.** There is a witness whenever $n$ has at least two distinct odd prime factors or $4\mid n$ with an odd prime factor. For each retained sequence there is a witness at **every sufficiently large index** satisfying (1), allowing also powers of two by dropping the restriction $m>2$ in this eventual assertion.
* **Complex roots.** For each retained sequence, a sufficiently large exception to the witness conclusion in (1) must have at least two distinct odd prime factors. Its largest prime $q$ must first divide the sequence at $H=n/q^{v_q(n)}$, with $H\mid q-(\Delta/q)$, and $C_n=(\Delta/q)qY^2$ for an integer $Y$, where $\Delta=P^2-4Q$.

Every squareful index, meaning every prime exponent is at least two, has $t\ge m$. So for almost every real-root pair in these boxes, **all sufficiently large squareful indices work**. For almost every complex-root pair there are at most $O_{P,Q}(X^{3/10})$ possible failures among squareful indices up to $X$. The coefficient exceptions have density zero even within either discriminant sign, since each sign contains a rectangle with $\gg B^3$ coprime pairs by elementary Möbius inversion.

More generally, the range includes every $n=kN$ with $N$ squareful and $1\le k\le(\log B)^{1-\epsilon}$, subject to the same lower threshold and radical convention. Indeed $t/d\ge n/\operatorname{rad}(n)^2\ge1/k$, even when $k,N$ have common factors.

This is a statement about most **sequences**. The [density-one argument](density-one.md) instead studies most **indices** for a fixed complex sequence. Neither conclusion supplies Granville's eventual threshold over all indices.

![The two large primes are counted after fixing the rest of the factorization.](coefficient-density.svg)

## 1. Why a divisor near the square root matters

Discard $|Q|<B^2/(\log B)^2$, costing $O(B^3/(\log B)^2)$ pairs. Also discard square discriminants, costing $O(B^2)$ since the two integral roots are $O(B)$. Order the roots by $|\alpha|\ge|\beta|$, and set $W=\log|\alpha|$. Then
$$
 \tfrac12\log|Q|\le W\le \log(2B),\qquad
 W=\tfrac12\log|Q|+O(\log\log B).
$$
Use the quadratic field and $z=(\beta/\alpha)^t$. The two principal ideals of the roots are coprime by $(P,Q)=1$ and are conjugate. Each prime dividing $Q$ splits, contributing a whole prime power to each side. In natural logarithms, the positive weights at places where $|z|_v<1$, normalized by the field degree, are
$$
 \tfrac t2 v_l(Q)\log l\quad(l\mid Q),
 \qquad t(W-\tfrac12\log|Q|).
$$
Omit the last weight if zero, as happens at complex roots. Their total is $tW$. Taking complements if necessary shows that the relative gap from half is
$$
 \eta=\min_{u\parallel |Q|}\frac{|\log u-W|}{2W}.
$$
Here $u\parallel |Q|$ means that $u$ is a divisor coprime to its complementary divisor.

Take $\delta=\epsilon/3$. The lemma below applied to $M=|Q|$ removes only the stated number of additional pairs and ensures
$$
 \eta\gg_\epsilon(\log B)^{-\delta}.
$$
Indeed $O(\log\log B)$ is negligible compared with $(\log B)^{1-\delta}$. All estimates hold uniformly for every retained $P$.

Now $C_n=\alpha^{td}\Phi_m(z)$, where $d$ is even. A square in the field would make $\Phi_m(z)$ a square. By the [explicit height inequality](height-gap.md) this would require
$$
 3\ge \frac{tW\eta^2}{d\log 2}\gg_\epsilon (\log B)^{\epsilon-2\delta}.
$$
This is impossible for large $B$. The same exceptional pairs work for every index since the gap is independent of $t,m$. Even the earlier constant 200 suffices.

## 2. A divisor estimate

**Lemma.** Fix $0<\delta<1$. Of the integers $M\le X$, at most $O_\delta(X(\log X)^{-\delta/40})$ have a divisor $u$ satisfying
$$
 |\log u-\tfrac12\log M|\le (\log X)^{1-\delta}.
$$
This is a weak form of a problem studied in much greater detail in the multiplication-table literature. We include an elementary estimate so that the result does not rely on the precise uniform range in any short-interval divisor theorem. See K. Ford, [The distribution of integers with a divisor in a given interval](https://doi.org/10.4007/annals.2008.168.367), *Annals of Mathematics* 168 (2008), 367–433, for context. We make no novelty claim for this estimate.

**Proof.** Write $L=\log X$, $Y=\exp(L^{1-\delta})$, $Z=\exp(L^{1-\delta/40})$ and $T=L^{1-19\delta/20}$. We can restrict to $X/L\le M\le X$. Write $M_{\le y}$ for the part supported on primes at most $y$, with full exponents. Its mean logarithm over $M\le X$ is bounded by
$$
 \sum_{p\le y}\frac{\log p}{p-1}\ll\log y
$$
by summing prime powers and using the elementary Chebyshev estimate for primes. Exclude the integers with $\log M_{\le Z}>L/4$ or $\log M_{\le Y}>T$. Markov's inequality costs $O(XL^{-\delta/40})$ in total.

Let $\omega_{>Y}$ count distinct primes larger than $Y$. Expanding the product over prime divisors, then using Mertens' prime reciprocal estimate, gives
$$
 \frac1X\sum_{M\le X}(5/4)^{\omega_{>Y}(M)}
 \le \prod_{Y<p\le X}(1+1/(4p))\ll L^{\delta/4}.
$$
Thus we may require $\omega_{>Y}(M)\le(5/4)\delta\log L$ at the same exceptional cost, since $(5/4)\log(5/4)-1/4>1/40$. Exclude also squares of primes above $Y$ dividing $M$, costing $O(X/Y)$.

Suppose $M=uv$ with $u$ as in the lemma. Both factors exceed $\exp(L/4)$ for large $X$, so each contains a prime above $Z$. Choose such primes $p\mid u$ and $q\mid v$. Set $w=M/(pq)$. Once $w$ is fixed we may specify the part of $u/p$ made of primes above $Y$ by choosing a subset of the prime divisors of $w$ above $Y$. There are at most
$$
 2^{(5/4)\delta\log L}=L^{(5/4)\delta\log 2}
$$
choices since these primes occur only once. Call the product $r$. We need not specify the smaller prime factors. They change $\log u$ by at most $T$ beyond $\log(pr)$. Since $\log M=L+O(\log L)$, the prime $p$ must lie in an interval of logarithmic length $O(T)$ centered up to this error at $L/2-\log r$.

Cover this interval by $O(T)$ intervals $[R,2R]$ with $R\ge Z/2$. For one such interval the Chebyshev bound gives $O(R/\log Z)$ choices for $p$, and $O(X/(wR\log Z))$ choices for $q>Z$ since $pq\le X/w$. If the last upper endpoint is below $Z$ there are no choices. Summing over $w\le X$ gives at most
$$
 O\left(\frac{X L T\,L^{(5/4)\delta\log 2}}{(\log Z)^2}\right)
 =O\left(X L^{-\delta(9/10-(5/4)\log 2)}\right).
$$
Here $9/10-(5/4)\log 2>1/40$, as required.

## 3. Recovering a prime at its first appearance

For real roots apply [the return theorem](return-rank.md) at mixed indices as in [the earlier Padé proof, §3](balanced-pade.md#3-from-a-nonsquare-to-a-witness). It excludes the alternative of an index prime times a square, which nonsquareness alone would miss. For $p^a$ or $2p^a$ with an odd prime $p$, an old prime would require $p\mid P\Delta$ or odd part at most three. Such indices and powers of two therefore need only the [fixed-support bound](free-prime.md), with its threshold depending on the sequence.

For complex roots use [the mixed sign argument, §3](complex-pade.md#3-how-to-force-the-sign) and the [two-prime-shape result](mixed-binary.md) for indices with one odd prime factor, plus [fixed support](free-prime.md) at powers of two. We do not exclude $v_q(n)=1$ in (1). For squareful indices $v_q(n)\ge2$ and $H$ is squareful. The [return count, §4](complex-pade.md#4-counting-the-possible-returns) with $\theta=1/2$ gives $O_{P,Q}(X^{3/10})$. Indeed every squareful $H$ can be written $a^2 b^3$ by separating odd exponents, giving $O(\sqrt Y)$ choices up to $Y$.

Run `python3 -B audit_coefficient_density.py` for [small checks](audit_coefficient_density.py) of the divisor enumeration and squareful decomposition. These do not establish a density estimate. This is a paper argument pending independent review. Ian Doxsee used Astra 6.3 extensively.
