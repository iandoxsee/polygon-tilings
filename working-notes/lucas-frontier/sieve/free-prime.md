# A large prime in the index of a Lucas sequence

**Research draft for review.** Fix coprime nonzero integers $P,Q$ with $P^2-4Q\ne0$ such that the ratio of the characteristic roots is not a root of unity. Set $U_0=0,\ U_1=1,\ U_{n+2}=P U_{n+1}-Q U_n$. Call a prime a witness at $n$ if it avoids the discriminant and first divides the sequence at $n$ with odd valuation. A first occurrence always refers to positive indices.

**Theorem.** For every fixed positive integer $M$, there is an effective bound beyond which **every prime $p$ gives a witness at $Mp$**. Both real and complex roots are allowed. More generally, with an effective $c>0$ depending on the sequence, the conclusion holds for all sufficiently large primes $p$ and all
$$
 1\le M\le c\frac{\log p}{\log\log p}.
$$
There is no squarefreeness condition on $M$. A second range, including arbitrary repetitions, is
$$
 \operatorname{rad}(n)\le c\frac{\log n}{\log\log n}
$$
for all sufficiently large $n$. The constants need not be practical. We may ignore any fixed finite set of primes and replace odd valuation by valuation **not divisible by a fixed integer $k\ge2$**, adjusting the constants. The argument includes Lehmer sequences as specified below.

The [common-exponent argument](gcd-height.md) handles **all** exponents simultaneously in narrower ranges.

![The same fourth-degree equation treats fixed multiples of a prime and repeated factors.](free-prime.svg)

[Granville, §7](https://arxiv.org/abs/1212.6306) conjectures an eventual threshold for each sequence over **all** indices. His recurrence uses $b=P,c=-Q$. We work in the nondegenerate setting. These ranges leave, for example, products of two large comparable primes and squares of large primes open in general. The result improves our earlier [fixed-multiplier sieve](pairs.md) for complex roots and [effective small-radical bound](../heights.md). We make no claim of priority over the literature.

## Why the degree need not grow with the largest prime

For an illustration, take $n=15p$ with $p>5$ prime. Write $u=\alpha/\beta$ and let $\zeta$ be a primitive 15th root of unity. At a prime where $u^p=\zeta$ after reduction, the order of $u$ is either $15p$ or 15, apart from the bad characteristics 3 and 5. In the second case $u$ must reduce to a **specific** 15th root, $\zeta^{1/p}$ with the inverse taken modulo 15. There are only finitely many fixed differences $u-\zeta^{1/p}$ to consider.

If every new valuation is even, the quadratic extension obtained by adjoining $\sqrt{u^p-\zeta}$ can therefore ramify only at a bounded set of primes. Writing $p=4j+b$ gives the quartic equation
$$
 y^2=u^b X^4-\zeta,\qquad X=u^j.
$$
Its coefficients stay in a finite set, its fields have bounded degree and discriminant, and the solution height must grow with $p$. Effective height bounds give the contradiction.

The general proof keeps track of the cost of the lower differences when the multiplier varies. We use one cyclotomic root throughout. This prevents the degree of the polynomial in the height estimate from growing with the index.

## 1. A statement about multiplicative orders

Fix a number field $K$, a finite set $S$ of places including all infinite places, and $k\ge2$. Write $h$ for the absolute logarithmic Weil height. Let $u$ be an $S$-unit of infinite order. Suppose that, outside $S$, every prime ideal at which the reduction of $u$ has exact order $n>2$ satisfies
$$
 k\mid v_{\mathfrak p}(u^n-1).
$$
Valuations are normalized to take integer values with value group $\mathbb Z$. Put $R=\operatorname{rad}(n)$ and $w=n/R$. With effective constants depending only on $K,S,k$, we claim
$$
 \log(2+n h(u))\ll \varphi(R)\log(2R) . \tag{1}
$$
For **every** prime $p\mid R$, put $r=R/p$. Under the same hypothesis we have
$$
 \log(2+n h(u))\ll \varphi(r)\big(\log(2r)+w h(u)\big). \tag{2}
$$
In (2) $p$ may occur repeatedly in $n$. The $w h(u)$ term is the price of allowing lower-order primes. Both inequalities are necessary for an exception.

### Local calculation

In (1) use $r=R,t=w$. In (2) use $r=R/p,t=wp$. In both cases $n=rt$. Take $L=K(\zeta)$ with $\zeta$ a primitive $r$-th root of unity, including $\zeta=1$ for $r=1$. Set
$$
 a=u^t-\zeta,\qquad F=L(\sqrt[k]{a}).
$$
The element $a$ is nonzero. Consider a prime $\mathfrak l$ of $L$ outside the places above $S$ and the prime divisors of $r$ at which $a$ has positive valuation. The reduced $\zeta$ has exact order $r$, by separability of $X^r-1$. Factoring $u^{rt}-1$ over $L$ gives
$$
 v_{\mathfrak l}(a)=v_{\mathfrak l}(u^n-1),
$$
since the other roots have distinct reductions. Reduction of $u$ has the same order in the smaller residue field. If that order is $n$, the valuation is divisible by $k$ even after multiplying by the ramification index.

Otherwise, let $d$ be the reduced order and take a prime $\ell\mid n/d$. Then $u^{n/\ell}=1$ after reduction. We cannot have $\ell\mid r$ since this would give $\zeta^{r/\ell}=1$. Thus $\ell$ divides $t$ and is absent from $r$. This is impossible in (1). In (2) it forces $\ell=p$. Choose the unique $\eta\in\mu_r$ with $\eta^p=\zeta$. Then $u^w$ is an $r$-th root with $p$-th power $\zeta$ in the residue field, so
$$
 \mathfrak l\mid u^w-\eta . \tag{3}
$$
Here divisibility means positive valuation, even when the element has denominators elsewhere. This also deals with residue characteristic $p$ when it has been removed. [Lean verifies the order argument](OrderDrop.lean) in an arbitrary commutative group.

### Field discriminant

Put $D=[L:\mathbb Q]\le[K:\mathbb Q]\varphi(r)$. By the compositum discriminant bound and the cyclotomic discriminant formula,
$$
 \log|\operatorname{disc}(L)|\ll_K D\log(2r).
$$
Indeed the cyclotomic discriminant is at most $r^{\varphi(r)}$ in absolute value. Use Bérczes–Evertse–Győry [1, Lemmas 3.2–3.4]. Outside the places above $k$, adjoining a $k$-th root is unramified wherever the valuation is divisible by $k$. At a ramifying prime the relative discriminant exponent is at most $k(1+v_{\mathfrak l}(k!))$, since $[F:L]\le k$. The sum of log norms of primes above $S,kr$ is $O_{S,k}(D\log(2r))$ and the factorial term costs at most $kD\log(k!)$.

For (2), the additional sum of log norms from (3) is at most
$$
 D h(u^w-\eta)\le D(w h(u)+\log 2)
$$
by the product formula, counting positive valuations with multiplicity. Thus
$$
 \log|\operatorname{disc}(F)|\ll_{K,S,k}
 \varphi(r)\big(\log(2r)+E\big)
$$
with $E=0$ for (1) and $E=w h(u)$ for (2).

### Applying the height theorem

Write $u^t=bX^4$ with $X$ an $S$-unit of $K$ and $b$ drawn from fixed representatives of the $S$-unit group modulo fourth powers. This finite list is effective by standard algorithms for units and ideal classes. For a single fixed $u$ we can simply take $b=u^{t\bmod4}$. In $F$ we have
$$
 y^k=b X^4-\zeta,\qquad y=\sqrt[k]{a}.
$$
Use the places $S_F$ above $S$. Both coordinates are $S_F$-integral, since $y^k$ is. The polynomial has degree 4 and no repeated roots. Its joint coefficient height including the multiplier of $y^k$ is $h(b)$ since $\zeta$ is a root of unity.

Write $s=|S_F|$, $d_F=[F:\mathbb Q]$ and $Q_S$ for the product of the norms of the finite primes of $S_F$. Then $s,d_F,\log Q_S\ll_{K,S,k}\varphi(r)$. For $k=2$ the bound [1, Theorem 2.2, (2.6)] at degree 4 reads
$$
 h(X)\le (16s)^{212\cdot4^4 s}
 |\operatorname{disc}(F)|^{8\cdot4^3} Q_S^{20\cdot4^3}
 \exp(50\cdot4^4 d_F h(b)).
$$
For fixed $k\ge3$, [1, Theorem 2.1, (2.4)] gives the same dependence after taking logarithms, with constants depending on $k$. In either case
$$
 \log(2+h(X))\ll_{K,S,k}\varphi(r)(\log(2r)+E).
$$
Since $t h(u)\le h(b)+4h(X)$ and $n=rt$, this proves (1) and (2).

## 2. Transfer to Lucas and Lehmer sequences

Take $K$ containing $\alpha,\beta$ and $u=\alpha/\beta$. For a Lucas sequence include in $S$ the places above $2PQ(P^2-4Q)$ and the prescribed finite set to ignore. For a Lehmer sequence use nonzero coprime integers $A=(\alpha+\beta)^2,Q=\alpha\beta$, $A-4Q\ne0$, with $u$ nontorsion. Include the places above $2AQ(A-4Q)$ and the primes to ignore. The term at odd $n$ has denominator $\alpha-\beta$, at even $n$ denominator $\alpha^2-\beta^2$, with numerator $\alpha^n-\beta^n$ in both cases. The roots are algebraic integers since they satisfy $X^4-(A-2Q)X^2+Q^2=0$. Thus $u$ is an $S$-unit and all denominators and $\beta$ are units outside $S$.

At a prime ideal of exact reduced order $n$, the underlying rational prime divides the term at $n$ and no earlier positive term. The valuation of $u^n-1$ is that of the term multiplied by the ramification index. Divisibility by $k$ passes in this direction even at a ramified prime. Consequently absence of a desired prime implies the hypotheses of §1.

For a fixed sequence $h(u)>0$ is constant. Inequality (1) gives $\log n\ll R\log(2R)$ at a failure, excluding $R\le c\log n/\log\log n$ for sufficiently small effective $c$ and sufficiently large $n$. For $n=Mp$ in the claimed range, $p>M$ eventually, $r=\operatorname{rad}(M)$ and $rw=M$. Inequality (2) gives
$$
 \log p\ll \varphi(r)\log(2r)+M\ll M\log(2M),
$$
again impossible for the stated range after decreasing $c$. This proves the theorem.

**A useful distinction.** For $n=p^2$, (2) has $r=1,w=p$. Its right side can grow linearly in $p$. For $n=pq$ with $p,q$ comparable, the factor $\varphi(r)$ can already be of order $\sqrt n$. Neither bound contradicts failure there. A direct route to Granville will need additional information.

## 3. Checks and sources

The [integer checks](audit_height.py) test the order step in finite cyclic groups and compare cyclotomic identities with Lucas terms. The [Lean log](heights-lean.txt) covers the local order argument and separate results on the [factor of three](triple.md). The discriminant and height estimates are paper proofs. For a different argument that permits **varying coefficients** and controls the cost of the omitted factors, see [three trace roots](trace-height.md).

~~~sh
python3 -B audit_height.py
bash verify_heights.sh | diff - heights-lean.txt
~~~

1. A. Bérczes, J.-H. Evertse and K. Győry, [Effective results for hyper- and superelliptic equations over number fields](https://arxiv.org/abs/1301.7168), arXiv version of 30 January 2013, Theorems 2.1 and 2.2, Lemmas 3.2–3.4.
2. A. Granville, [Primitive prime factors in second-order linear recurrence sequences](https://arxiv.org/abs/1212.6306), Acta Arith. 155 (2012), §7.

Ian Doxsee used Astra 6.3 extensively in the project. ChatGPT and Codex assisted with the mathematics, code and exposition. Independent external review is pending.
