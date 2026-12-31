# How a power of two compensates for missing primes

[Common quarter test](common-quarter.md) · [Lean operator lemma](DyadicBudget.lean) · [Numerical checks](audit_common_quarter.py)

**Proof draft for review.** Ian Doxsee used Astra 6.3 extensively. The operator calculation is checked in Lean. This argument depends on the written arithmetic of [the companion note](common-quarter.md) and the path and Fourier expansion proof in [Even indices, §3](../even-indices.md).

Use **row one or two** of the companion note. Thus $P,Q$ are nonzero coprime integers with $P^2>4Q$, and either $4\mid P,\ Q>0$ or $P\equiv2\bmod4,\ Q<0,\ Q\equiv1\bmod4$. We seek a prime outside $P^2-4Q$ first dividing $U_n$ with odd valuation. Put $n=2^a m$, $a\ge4$, $m>1$ odd. Let $S$ consist of the odd primes occurring to odd exponent in $Q$ in the first case, or in $(-Q)(P^2/4-Q)$ in the second, **omitting** primes dividing $m$.

For each $\ell\in S$ let $w_\ell$ be the 2-adic valuation of the least even positive $r$ such that $\ell^r=1\bmod m$. We claim a witness whenever
$$
 2+\sum_{\ell\in S}2^{v_2(\ell^2-1)-3+w_\ell}\ \le\ 2^{a-3}. \tag{2}
$$
One can replace every $w_\ell$ by $\max_{p\mid m}v_2(p-1)$ since the lcm of the prime-power totients is an eligible exponent. This version requires no order calculations. Neither bound depends on the exponents of the odd primes in $m$.

**Example.** For $(P,Q)=(4,3)$ at $m=5$, the common odd test cancels. Here $S=\{3\}$ and $w_3=2$. Inequality (2) gives $2+4\le2^{a-3}$ starting at $a=6$, so $320$ works. More broadly, $a\ge6$ suffices for every odd $m>1$ whose prime factors are all different from $1\bmod8$. The primes may be arbitrarily large, arbitrarily numerous and repeated arbitrarily often. This is a sufficient bound. It gives no conclusion at all odd indices.

![At 320 the available value reaches eight, above the required six.](dyadic-budget.svg)

## 1. Keep the long interval

Write $b=a+1$, $M=2^b m$ and $L=M\prod_{\ell\in S}\ell$. In [the companion argument, §§1–2](common-quarter.md), take the automorphism and unit multiplier both equal to a lift of $g=1+4m$ modulo $2M$ prime to $L$. In both coefficient classes the dyadic comparison works for this automorphism. Define on odd residues modulo $2M$
$$
 F(x)=\sum_{M/4<j<M/2,\ (j,M)=1}\lfloor jx/M\rfloor \bmod2.
$$
Norm the test unit only to $K_M$, removing the odd primes in $S$. At this level pairing the cosine sign with the unit gives $F(xg)+F(x)$. Pairing the translated sign changes $x$ to $x/g$. Inverse differences equal forward differences followed by invertible translations. Thus failure implies
$$
             \delta_g^2\prod_{\ell\in S}\delta_\ell F=0,\qquad
             \delta_t f(x)=f(tx)+f(x).
$$
Here even $m\mid x$ is allowed. The geometric numerator and denominator are nonzero since $x$ is odd, and the full norm is positive since after removing the external primes the unit comes from the pure dyadic field with even relative degree $\varphi(m)$.

## 2. Pass to one cyclic group

Put $e_\ell=v_2(\ell^2-1)-3+w_\ell$. With $r$ from (2), repeated difference of squares gives $v_2(\ell^r-1)=2+e_\ell$. Likewise $v_2(g^{2^j}-1)=2+j$. Hence modulo $2M$ the cyclic group of $g$ consists of all units equal to 1 modulo $4m$, and $\ell^r$ generates the subgroup of $g^{2^{e_\ell}}$. These statements follow by counting the available lifts, including the trivial subgroup when the exponent is large.

Consequently $1+[\ell]$ divides $1+[g]^{2^{e_\ell}}=(1+[g])^{2^{e_\ell}}$ in the binary group algebra. Multiply and apply (2). The operator killing $F$ divides
$$
      (1+[g])^{2^{a-3}}=1+[g^{2^{a-3}}].
$$
[The Lean lemma](DyadicBudget.lean) proves this implication for any finite collection of shifts once their power relations and the numerical inequality are supplied. To use its regular representation, encode the function $t\mapsto F(tx)$ on the unit group for each fixed odd $x$ using the basis $[t^{-1}]$. This also covers nonunit $x$.

It follows that $F(x)=F(x')$ for odd $x,x'$ equal modulo $2^{b-2}m$. In fact take a power of $g^{2^{a-3}}$ carrying $x$ to $x'$ on the dyadic component. It fixes the odd component.

## 3. The last nontrivial shear

Let $d=\operatorname{rad}(m)$ and $M_0=2^b d$. Taking $x=(m/d)y$ descends the equality to the corresponding floors at $M_0$ for odd inputs equal modulo $2^{b-2}d$. Indeed the **difference** of the two floor summands is even under reflection and periodic modulo $M_0$. Whole periods cancel, the endpoints are nonunits and the last quarter is preserved or reflected as $m/d=1$ or $3\bmod4$.

Here are the changes to [the path proof](../even-indices.md#3-at-least-two-factors-of-two-in-the-index-and-d1). Use shear with lower left entry $c=2^{b-2}d$ and diagonal entries one. As in [the step-four version](../four-d.md), it fixes the auxiliary vertex, preserves odd denominators and leaves the adjusted edge arguments congruent modulo $c$. Indeed on an edge with denominators $l,e$ the adjusted input is zero modulo $r=(e,d)$ and $l/(e/r)$ modulo $M_0/r$. Both conditions are preserved modulo the corresponding factors of $c$ because $d$ is squarefree. The linear correction is even since $c\cdot3\cdot2^{b-6}\varphi(d)$ is even for $b\ge5$. Thus each edge change vanishes modulo four, and the same path identity and eta transformation give a square root with bounded Fourier denominators.

For clarity the four weights at $N=Av$ are $\mu(d/v)$ times $2,-5,4,-1$ for $A=2^b,2^{b-1},2^{b-2},2^{b-3}$ respectively, $v\mid d$. Remove even weights by integral Euler products with integral inverses. Terms at $A=2^{b-3}$ cancel since $N\mid c$. For the remaining odd weights the transformed rates are
$$
       \gcd(N,c)^2/N=2^{b-3}v.
$$
The least rate occurs uniquely at $v=1$, below all remaining untransformed rates. Its coefficient is an odd integer times a root of unity. After removing the leading monomial and normalizing the constant to one, the square root must be integral at every prime above two. Otherwise clear the minimal common denominator at such a prime and reduce the square, impossible in a power series domain. Its square's first nonconstant coefficient must then be divisible by two, contradicting the displayed rate calculation. This last part uses the bounded-denominator input in the cited proof. It has not been formalized here.
