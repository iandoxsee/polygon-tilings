# When the new exponents have greatest common divisor one

**Proof draft for review.** Fix a coprime nondegenerate Lucas or Lehmer sequence in the conventions of [the large-prime argument](free-prime.md#2-transfer-to-lucas-and-lehmer-sequences). At index $n$, record the valuations of the term at primes making their first appearance there, away from the discriminant. Any prescribed finite set of primes may also be ignored. Let $g_n$ be their greatest common divisor, taken as zero for the empty list.

**Claim.** We have $g_n=1$ for every sufficiently large index with prime factors in a fixed finite set, and at every $Mp$ for fixed $M$ and sufficiently large primes $p$. The bounds are effective. More quantitatively, for any fixed $\varepsilon>0$ and sufficiently large $n$, **either** of the following hypotheses suffices.
$$
 \operatorname{rad}(n)\le(\log n)^{1/5-\varepsilon},
 \qquad
 n=Mp,\quad p\text{ prime},\quad M\le(\log n)^{1/9-\varepsilon}.
$$

![The examples 3 and 5 have greatest common divisor 1 although neither is 1.](gcd-height.svg)

For example the list $3,5$ passes this test, whereas $3,9$ passes the odd-exponent test but fails this one. Equivalently, the product of the new prime powers cannot be a perfect power of any exponent greater than one, counting 1 as a perfect power. This does not require a prime with valuation exactly one.

The [earlier estimate](free-prime.md) allows a wider range for each *fixed* exponent. We cannot simply apply it infinitely often. The missing step is to bound a possible common exponent. The key observation is that at a suitable place the normalized cyclotomic value is exponentially close to **one**. When both complex roots have the same absolute value, this place will be finite.

## 1. Isolating the old part

Work in a fixed number field $K$ containing the roots $\alpha,\beta$ and write $u=\alpha/\beta$. As in the earlier proof take a fixed $S$ containing the infinite places and all places above the excluded primes, $2AQ(A-4Q)$ and the rational primes ramifying in $K$, with $A=(\alpha+\beta)^2$. We prove the conclusion after discarding all these rational primes, which suffices. Write $R=\operatorname{rad}(n)$, $w=n/R$ and $n>2$. Suppose the retained valuations are divisible by some integer $k\ge2$, choosing $k=2$ if none occur. Put
$$
 B_n=\beta^{\varphi(n)}\Phi_n(u).
$$
It is a nonzero rational integer by inverse pairing. Outside $S$ a prime $\ell\nmid n$ dividing $B_n$ is new and has the same valuation in the term. This follows from exact order $n$ and the cyclotomic product.

If $\ell\mid n$, write $n=\ell^a m$ with $\ell\nmid m$. A prime over $\ell$ dividing $B_n$ gives reduced order $m$, since $\Phi_n$ reduces to $\Phi_m^{\varphi(\ell^a)}$. Its valuation in $B_n$ is one. Indeed $B_n$ divides, up to local units, the geometric quotient
$$
 (u^n-1)/(u^{n/\ell}-1).
$$
Expanding around $u^{n/\ell}=1$ modulo the prime, the constant term $\ell$ has valuation one and all the remaining terms have valuation at least two, since $\ell$ is odd and unramified. Hence
$$
 B_n=d\,y^k\epsilon,
 \qquad d\mid R,\quad y\in\mathbb Z_{>0},\quad \epsilon\in\mathcal O_{K,S}^\times .
$$
Here $d$ consists of the old factors outside $S$ and $y^k$ of the new ones. The product over primitive roots of unity gives $\log|B_n|\ll n$, with constants throughout depending only on the fixed data. Thus $k\ll n$ and $\log y\ll n/k$.

## 2. A bound for the exponent

Use one of two choices of $r,t$ with $n=rt$. Write $F_r(X)=\Phi_r(X)$ except that $F_1(X)=1-X$. We have
$$
 a=F_r(u^t)=C y^k\eta,\qquad \eta\in\mathcal O_{K,S}^\times .
$$
The height $h(C)$ is at most a constant times $H$ as follows.

* For $r=R,t=w$, use $F_R(X^w)=\Phi_n(X)$. Take $C=d$, $H=\log(2R)$.
* For $n=Mp$ we can suppose $p>M$, since otherwise the eventual inequality below holds trivially. Take $r=\operatorname{rad}(M)$, $w=M/r$, $t=wp$. Then $F_r(u^{wp})=F_r(u^w)\Phi_n(u)$, including $M=1$. Take $C=d F_r(u^w)$ and $H=M$. The product over roots gives $h(F_r(u^w))\ll rw=M$. If $p\mid d$, the order calculation gives $u^M=1$ modulo a prime over $p$, so $\log p\le [K:\mathbb Q]h(u^M-1)\ll M$. Thus $\log d\ll M$ in every case.

Here the power of $\beta$ is an $S$-unit. Choose a fixed place $v$ with $|u|_v<1$, which exists by the product formula and positive height. For all sufficiently large $t$, uniformly in squarefree $r$,
$$
 a\ne1,\qquad \log|a-1|_v\le-c t
$$
for some $c>0$. Indeed $F_r(z)=\prod_{j\mid r}(1-z^j)^{\mu(r/j)}$. The linear coefficient is $\pm1$, giving the assertion immediately at a finite place. In the complex disk $|z|\le1/2$ the factors with $j\ge2$ have total logarithm bounded in absolute value by $2\sum_{j\ge2}|z|^j$. Thus $F_r(z)=1-\mu(r)z+O(|z|^2)$ uniformly.

Fix a basis $\eta_1,\ldots,\eta_s$ of the free part of the $S$-unit group. Reduce the exponents of $\eta$ modulo $k$, absorbing the multiples of $k$ into $Y$ and torsion into $C$. Then
$$
 a=C\eta_1^{b_1}\cdots\eta_s^{b_s}Y^k,\qquad 0\le b_i<k .
$$
As $h(a)\ll n$ and $H\ll n$, taking heights gives $h(Y)\ll1+n/k$. Apply [Bérczes–Evertse–Győry, Proposition 3.10](https://arxiv.org/abs/1301.7168) to this product minus one. The number of factors, field, place and unit basis are fixed. The only varying heights are those of $C$ and $Y$, and the largest exponent is $k$. The estimate covers both finite and infinite places. We obtain
$$
 t\ll H(1+n/k)\log(2k),\qquad k\ll rH\log(2rH). \tag{1}
$$
For the second inequality use $k\ll n=rt$, then invert $k/\log(2k)\ll rH$. If $t$ is bounded the second inequality follows directly from $k\ll n$.

## 3. Keeping the constants uniform in $k$

Return to [the quartic proof](free-prime.md#field-discriminant), with $L=K(\zeta_r)$ and $F=L(\sqrt[k]{u^t-\zeta_r})$. Its local argument is valid for this $k$. Write $E=0$ in the first case and $E=w$ in the second, absorbing $h(u)$ in the constants. Tracking the dependence in that proof gives
$$
 \log|\operatorname{disc}F|\ll k r\big(\log(2r)+E+k\log(2k)\big).
$$
Indeed the sum of log norms of possible ramifying primes in $L$ is $O(r(\log(2kr)+E))$. The additional factorial term in the relative discriminant is bounded by $k[L:\mathbb Q]\log(k!)$. The degree, number of places above $S$, and logarithm of the product of their finite norms are all $O(kr)$.

For the quartic $y_0^k=u^{t\bmod4}X^4-\zeta_r$ at $X=u^{\lfloor t/4\rfloor}$, the coefficient height is bounded. Theorem 2.1, (2.4) of the same reference has exponents $O(k^3 s_F)$ on $24s_F$ with $s_F$ the number of places over $S$, and $O(k^2)$ on the discriminant and finite norm product. Its exponential term has logarithm $O(k^2[F:\mathbb Q])$. Use Theorem 2.2 at $k=2$. Since $h(X)=\lfloor t/4\rfloor h(u)$, these estimates give
$$
 \log n\ll k^4 r\log(2kr)+k^3 r E .
$$
By (1), $k\ll R\log^2(2R)$ in the first case and $k\ll M^2\log(2M)$ in the second. Consequently a failure requires respectively
$$
 \log n\ll R^5\log^9(2R),\qquad
 \log n\ll M^9\log^5(2M).
$$
This proves the claim. Neither estimate decides prime squares or products of comparable primes in general.

[Integer checks](audit_height.py) cover the cyclotomic identities and old-prime valuations in examples. The logarithmic estimates and the argument as a whole are on paper. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and writing. Independent review is pending. No novelty claim is made.
