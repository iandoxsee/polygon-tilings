# Almost every squarefree support, all exponents at once

The [all-positive-exponent draft](all-supports.md) now includes exponent one by a different argument. This note gives a separate construction via a useful prime in the support.

**Proof draft for review.** Fix nonzero coprime integers $P,Q$ such that the characteristic roots of $X^2-PX+Q$ have nontorsion ratio. Use $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$. A witness is a prime not dividing $\Delta=P^2-4Q$ whose first appearance at a positive index is at $n$, to odd valuation.

**Claim.** For some $\rho>0$ depending on the sequence, all but
$$
 O_{P,Q}\big(Y/(\log Y)^\rho\big)
$$
squarefree $R\le Y$ have the following property. **Every** index
$$
 n=\prod_{l\mid R}l^{a_l},\qquad a_l\ge2
$$
has a witness. The product ranges over primes. Both real and complex roots are allowed. For $|Q|>1$ we may fix any $K\ge1$ in advance and require witnesses simultaneously at **all** $kn$ with $1\le k\le K$. The constants and $\rho$ may then depend on $K$ too. We allow $k$ to share factors with $R$.

Thus one bad choice of the exponents disqualifies the entire support. For example at $R=35$ the test would have to cover every $5^a7^b$ with $a,b\ge2$ before counting 35 as successful. This is an illustration of the quantifiers, not a verdict on 35. The proportion is taken among squarefree integers ordered by size, since their count is asymptotic to $6Y/\pi^2$.

![A single support represents a grid of exponents.](supports.svg)

**A consequence for indices.** Among squareful integers $n\le X$, where every prime occurs at least twice, the number missing a witness is
$$
 O_{P,Q}\big(\sqrt X/(\log X)^\rho\big).
$$
We give a direct count in §4. The claim does not settle [Granville's question](https://arxiv.org/abs/1212.6306). In particular, no conclusion about all squarefree indices follows from a conclusion about most squarefree supports.

## 1. One useful prime anywhere in the support

If $|Q|=1$ the roots are real by nondegeneracy. In fact every sufficiently large squareful index works by [the reciprocal estimate, §7](reciprocal.md#7-any-number-of-prime-factors), since both gaps are $1/2$ and $W\ge\log_2((1+\sqrt5)/2)>1/4$. Take $K=1$ in this case.

Assume now $|Q|>1$. For an index $N=kn$ as above put $m=\operatorname{rad}(N)$ and $t=N/m$. Then
$$
 t/\varphi(m)\ge N/m^2\ge 1/k\ge1/K.
$$
Apply [the cyclic-field argument](aligned.md) with $c=1/K$, using precisely the prime set of (2) there and its fixed power of two $g$. Denote that positive-density set of primes, with a sufficiently long initial segment removed, by $\mathcal P$.

Two details extend that proof beyond its main statement.

1. Suppose **no index prime divides** $C_N=\Phi_N(\alpha,\beta)$. We may then use **any** $p\in\mathcal P$ dividing $R$, even when a larger prime divides $N$. In §2 of the cyclic-field argument maximality is used only to locate the possible index prime. Every prime of $C_N$ now avoids $N$ and occurs to even order under failure. The disjointness of the pieces over those primes is unchanged. The subsequent sign and size estimates are uniform in $m/p$.
2. For odd $P,Q$ and complex roots we can drop the extra restriction on $t$ in that argument when $m/p$ has at least $g$ distinct prime factors greater than three. This excludes only supports with boundedly many factors. The proof follows.

In the notation of [§7](aligned.md#7-odd-coefficients-and-complex-roots) write $k'=m/p$ and $w^6=1$. Use the square classes of $T_I(w^e)$ in $L^\times/L^{\times2}$, written additively. They are well-defined since the traces $w^e+w^{-e}$ are rational and $p>3$. All are units at the dyadic places. At $1,-1$ this follows from §7 there, and for a primitive third or sixth root one can square the value and use the quotient of the products at $1$ or $-1$ for cosets $3I$ and $I$, without assuming $3\in J$.

Let $u$ be the product of the prime divisors of $k'$ strictly greater than three, and $v=k'/u$. For each $e\mid v$ the terms at $ed$, $d\mid u$, in formula (3) there have the same trace argument because $d\equiv\pm1\bmod6$. The sign of the Möbius exponent disappears in square classes. Their sum is therefore
$$
 \left(\prod_{r\mid u,\ r\ {\rm prime}} (1+\sigma_r)\right)[T_{eI}(w^e)],
$$
where $\sigma_r$ acts on cosets by multiplication by $r$. Write $\tau$ for a generator of the cyclic Galois group of order $g$. Every $1+\sigma_r$ is divisible by $1+\tau$ in the binary group algebra, and $(1+\tau)^g=1+\tau^g=0$. Hence at least $g$ factors kill the sum. Thus each $R_I(w)$ is a square in $L$, giving the required dyadic square class of every ratio. No prime-order assumption on 3 is needed.

We have proved that if $R$ contains a prime of $\mathcal P$ and has at least $g+3$ prime factors, **any failure** in our family requires an index prime dividing $C_N$.

## 2. Counting all possible returns on one support

With at least two odd primes in the index, [the order argument](complex-pade.md#3-how-to-force-the-sign) applies for either discriminant sign. Any index prime dividing $C_N$ is the largest prime $q$ of $N$, has first appearance
$$
 H=N/q^{v_q(N)},\qquad H\mid q\pm1,
$$
and avoids $PQ\Delta$. Take the primes in $\mathcal P$ larger than $K$, so $q>K$, $q\mid R$, $q\nmid k$. Thus
$$
 H=k\,h,\quad h\text{ squareful},\qquad R=q\,\operatorname{rad}(h).
$$
The crucial point is that **the exponent of $q$ is gone**. A pair $H,q$ and a choice of $k$ recover the whole support. We count triples even if the return does not actually cause failure.

At most $O_K(\sqrt T)$ eligible pairs $(H,k)$ have $H\le T$. Indeed each squareful $h$ has a representation $a^2 b^3$ by separating odd exponents, and $\sum_b b^{-3/2}$ converges. For fixed $H$ there are $O_{P,Q}(H)$ possible $q$ since they divide the nonzero integer $U_H$ and $\log|U_H|=O_{P,Q}(H)$. Also $q\le Y$ and $q\equiv\pm1\bmod H$ give $O(Y/H)$ choices, using $H\le Y+1$.

Below $H=\sqrt Y$ the first estimate sums to $O_{P,Q,K}(Y^{3/4})$. Above it the second sums to the same bound over dyadic intervals. Thus even allowing **every** exponent assignment adds only $O_{P,Q,K}(Y^{3/4})$ possible exceptional supports through this route. In the real case the [return theorem](return-rank.md) already settles such indices for $N\ge13$.

## 3. Counting the other supports

Here are elementary details of the logarithmic saving. Let $f$ be either the indicator of integers avoiding every prime of $\mathcal P$, or $f(j)=2^{-\omega(j)}$, where $\omega$ counts distinct primes. In both cases $0\le f\le1$ and $f(p^a j)\le f(j)$ for all primes. For $Y\ge3$,
$$
 \sum_{j\le Y} f(j)
 \ll \sqrt Y+\frac{Y}{\log Y}\sum_{j\le Y}\frac{f(j)}j.
$$
Indeed above $\sqrt Y$ insert the weight $2\log j/\log Y$, expand $\log j=\sum_{p^a\mid j}\log p$ over positive prime powers, and use $\sum_{p^a\le x}\log p\ll x$.

In the first case the reciprocal sum is at most the Euler product over allowed primes up to $Y$, hence
$$
 \ll \log Y\exp\left(-\sum_{p\le Y,\ p\in\mathcal P}\frac1p\right).
$$
The prime density $\gamma>0$ gives a reciprocal sum $(\gamma+o(1))\log\log Y$ by partial summation. In the second case the Euler factors are $1+1/(2(p-1))$, giving $O(\sqrt{\log Y})$ by Mertens' estimate. The indicator of $\omega(j)<g+3$ is at most $2^{g+3} f(j)$ in this second case. Thus $\rho=\min(1/2,\gamma/2)>0$ works. Together with §2 this proves the claim.

## 4. Counting squareful indices

Write $n=a^2 b^3$ as above. If $n$ has no prime in $\mathcal P$ or fewer than $g+3$ prime factors, then $a$ has the same deficiency. For $b\le X^{1/6}$ apply §3 up to $\sqrt{X/b^3}\ge X^{1/4}$ and sum $b^{-3/2}$. Larger $b$ contribute $O(X^{5/12})$ even without restrictions. The remaining possible failures are returns. At fixed $H$ the largest prime $q$ has exponent $j\ge2$ and $H$ is squareful. The [return count](complex-pade.md#4-counting-the-possible-returns) with $\theta=1/2$ gives $O_{P,Q}(X^{3/10})$, as required.

Run `python3 -B audit_supports.py` for the [finite checks](audit_supports.py). The checks do not establish density or the class field theory inputs. This proof draft requires independent review. Ian Doxsee used Astra 6.3 extensively.
