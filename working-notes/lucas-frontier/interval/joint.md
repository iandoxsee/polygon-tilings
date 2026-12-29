# Several missing primes when the joint difference survives

**Written deduction for review.** Keep the coefficient hypotheses of [adjoining a missing prime](../missing.md), in particular $4\mid P$, $Q>0$ odd with squarefree part $D\equiv1\bmod4$, $(P,Q)=1$, $P^2>4Q$. Take odd $n$ with $m=\operatorname{rad}(n)\ge5$ and let $S$ be the primes of $D$ missing from $m$. Suppose $|S|\ge2$.

We propose a witness at $n$ whenever the quarter changes at $m$ satisfy
$$
 \left(\prod_{\ell\in S}\Delta_\ell\right)T_m(x,u)\ne0
$$
for at least one pair $x,u$ with $u$ a unit. The [general criterion](general.md) tests this on the divisor groups. This method complements [quadratic descent](../descent.md), which can apply even when this product is identically zero.

## Why the arithmetic gives the product

After sampling to $m$, use $L=m\prod_{\ell\in S}\ell$ in §§1–3 of the one-prime proof. The quadratic field still lies in $K_L$, and a nonsquare at one missing prime with identity everywhere else negates $\sqrt Q$. The field $K_m(\sqrt Q)$ is therefore quadratic over $K_m$, with the identical norm and valuation argument.

Choose $x$ odd and coprime to every missing prime. Choose $u$ positive odd, a unit modulo $L$ with $(u/D)=1$. These choices impose no restriction on $x$ or unit $u$ modulo $m$. There are at least three primes in $L$, even if $m$ itself is prime. This is the size condition used in §2 of that proof. In detail the full norm has positive sign, multiplication by $u$ has an even number of cycles on a quadratic character coset when $x$ is a unit, and for nonunit $x$ the same fiber argument applies at $L/(x,L)$. In the case of exactly one removed prime the remaining conductor still has at least two primes, ensuring positive norm. At each ramified reference prime $r$ the conductor $L/r$ likewise has at least two primes. Hence its norm sign is positive or, in the geometric-sum case, the exponent $\varphi(L/r)/2$ is even. The dyadic comparison is unchanged.

For $m\nmid x$ descend the unit $E_L(x,u)$ one missing prime at a time. At level $t\ell$ its norm to $K_t$ is
$$
 E_t(x,u)/E_t(\ell^{-1}x,u).
$$
This is the fiber identity of §3 there. At each stage use a lift of the inverse prime to the remaining conductor, preserving coprimality with all primes still to remove. The resulting real bit on the negative embeddings of $\xi$ is exactly $\prod_{\ell\in S}\Delta_{\ell^{-1}}T_m(x,u)$. If $m\mid x$, each fiber over $K_m$ instead runs through the full unit set at the missing conductor, giving a square of a real norm with positive sign.

As before, a possible old prime $q$ has $m/q\mid q\pm1$. Multiplication of $x$ by $q$ acts by Frobenius on the reduced unit at $q$, preserving every extra residue symbol. The real bit at $qx$ is zero term by term by the same interval cancellation or the $m\mid qx$ case. Under failure reciprocity therefore forces the real bit to vanish identically. Replacing inverse multipliers by direct ones only translates the whole vector. This proves the stated criterion.

## Two consequences

* At $m=35$ take $P=32$, $Q=11\cdot19$. Here $11^2=16$, $11^3=1$ and $19=-16$ modulo 35. The two actions generate the same order-three group modulo sign. The [period calculation](README.md) and the odd-order argument in [§3](general.md) give a witness for every $5^a7^b$ with $a,b\ge1$.
* Let $m$ be any product of at least two distinct primes congruent to 7 modulo 8. At each such prime 2 is a square of odd order in the multiplicative group, so its order modulo $m$ is odd. Its action is nontrivial modulo the period subgroup by [the doubling obstruction](../../lean/FirstPrimes/QuarterTwoThree.lean). If each missing-prime subgroup contains 2 up to sign, all joint differences survive, regardless of the number of missing primes. This gives unbounded radicals and coefficients. For instance one can take arbitrarily many missing primes congruent to 2 modulo $m$ and 1 modulo 4 by CRT and Dirichlet's theorem, take their product as $Q$, and then choose $P$ sufficiently large, coprime and divisible by four.
