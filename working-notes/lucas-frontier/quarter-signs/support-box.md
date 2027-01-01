# Unlimited exponents throughout a polynomial range of radicals

[Earlier coefficient sieve](box-sieve.md) · [Height gap](../sieve/height-gap.md) · [Trace height](../sieve/trace-height.md)

**Claim for review.** Let $0<\delta<1/4$ be fixed. In the signed coefficient box of radius $B$, fix either nonzero coefficient and vary the other. Uniformly in the fixed coefficient, at most
$$
                        B^{1/2+2\delta+o(1)}
$$
eligible choices have even one failed witness at **any** index
$$
                      n>30,\qquad R=\operatorname{rad}(n)\le B^\delta.
$$
In particular every exponent is unrestricted, including when the number of prime factors grows. Both signs of the discriminant are covered. This supersedes the restricted-exponent table in [the earlier proof](box-sieve.md) on the two coordinate directions. The estimate counts coefficients, so it cannot settle a given prescribed pair. The argument uses the project's two height bounds and the previous large sieve.

## 1. Isolate the exceptions requiring the weaker height estimate

Write $X=B^\delta$. The [three-trace bound](../sieve/trace-height.md) gives $\log n\ll R\log(2RB)$ at failure. Each exponent therefore has $O(X\log B)$ choices. We will only need this bound on one free exponent.

First count all prime powers. There are at most $O(X^2\log B)$ possible indices at failure. Next count indices where some prime $q\mid n$ divides $C_n=\Phi_n(\alpha,\beta)$. By reduction of the cyclotomic polynomial the ratio has order $H=n/q^{v_q(n)}$ modulo $q$, including order 1 at a repeated root. It follows that $H\mid q-1$ or $H\mid q+1$ by Frobenius. Thus for each $q\le X$ there are at most $\tau(q-1)+\tau(q+1)=B^{o(1)}$ choices for the **entire remaining index**. The total over this second case is $X^2 B^{o(1)}$. These are bounds for the union of possible indices across the box.

Every other failure has $C_n=y^2>0$. Indeed all primes dividing it are off the index, so they have even valuations and are $\pm1\bmod n$. Hence $y^2\equiv1\bmod n$ if $|C_n|=y^2$. To fix the sign, write $n=l^a D$ with $l$ odd prime, $l\nmid D$, $D>1$. Modulo $l$,
$$
 C_n=\frac{\Phi_D(\alpha^{l^a},\beta^{l^a})}
              {\Phi_D(\alpha^{l^{a-1}},\beta^{l^{a-1}})}
                \equiv1.
$$
The denominator is nonzero since otherwise the reduced ratio would have order $D$, forcing $l\mid C_n$. If $l\mid Q$ it is a unit directly. The congruence uses symmetry of $\Phi_D$ and Frobenius. The negative sign is impossible. This is the sign argument of [All supports §1](../sieve/all-supports.md) with prime powers counted separately.

## 2. Uniform size of the weight gap

Let $w=n/R$ and $z$ be the $w$th power of either root ratio in the root field. Then $\Phi_R(z)$ is a square in that field since the removed root power has even exponent $\varphi(n)$. The [height-gap inequality](../sieve/height-gap.md) gives
$$
                     h_2(z)\eta^2\le3\varphi(R),
$$
where $h_2$ is logarithmic height in bits, and $\eta$ is the least distance of a normalized subset of the weights at $|z|_v<1$ from one half. We only need a polynomial lower bound on $\eta$. Here are the details to ensure uniformity as the pair varies.

* For integer roots take $z$ with the larger absolute root $A$ in the numerator before powering. Then $2\le A\le2B+1$ and there is no small infinite place. Subset shares are $\log v/\log A$ with $v$ a unitary divisor of $A$, meaning $\gcd(v,A/v)=1$. Since $v^2\ne A$, the gap is $\gg B^{-2}/\log(2B)$ by comparing two unequal positive integers.
* For real irrational roots let $A$ be the modulus of the larger root and use smaller over larger. Then $1<A\le2B+1$. For each subset or its complement we may omit the one small infinite place, leaving share $\log v/(2\log A)$ with $v$ a unitary divisor of $|Q|$. Indeed the two principal root ideals are coprime, so each rational prime of $Q$ splits and contributes its full prime power to the numerator at one place. The small archimedean weight before normalization is $w(2\log A-\log|Q|)/2$ and total height is $w\log A$ in the same log base. Now $A$ is a quadratic irrational algebraic integer. The absolute norm of $A-v$ is at least 1 and its conjugate factor is $O(B)$, so $|A-v|\gg1/B$. Thus the gap is again $\gg B^{-2}/\log(2B)$.
* For complex roots the finite-place calculation is unchanged, with no small infinite place. The shares are $\log v/\log Q$ for unitary divisors of $Q>1$. Use the first bound again.

These computations use the root field itself, since extending it can split a weight. See also [the reciprocal calculation §§5–7](../sieve/reciprocal.md). In all cases $h_2(z)\ge w/2$ by the elementary lower bound in [Trace height](../sieve/trace-height.md). Therefore
$$
                w\ll R B^4\log^2(2B),\qquad n\ll X^2 B^4\log^2(2B).
$$

## 3. Count exponent vectors jointly

For each $R\le X$ there are $k=\omega(R)=O(\log B/\log\log B)$ prime factors by $k!\le R$. The polynomial bound on $n$ gives **a sum of exponents** at most $C\log B$. The number of positive vectors is at most
$$
             {\lfloor C\log B\rfloor\choose k}=B^{o(1)}
$$
uniformly, by the usual $(eC\log B/k)^k$ bound. Hence the remaining indices contribute only $XB^{o(1)}$ candidates. In particular the number of possible indices for all three cases is $X^2 B^{o(1)}$. By [the single-index estimate §§2–4](box-sieve.md), each one costs at most $B^{1/2+o(1)}$ coefficient choices on the line, independently of exponent size. This proves the claim.

**Sharper part.** If we only count failures off prime powers and without an index prime in $C_n$, the bound is $B^{1/2+\delta+o(1)}$. The extra factor $X$ in the full statement comes entirely from the two cases isolated in §1.
