# Requiring all the local signs at once

[Exact square](audit27.md) · [Bounded twists](margin33.md) · [Prime count audit](audit33.md) · [Four-sign predecessor](four32.md) · [Lean](Signs33.lean) · [Numerical implications](Budget33.lean)

## What the comparison buys

Write $K=\mathbb Q(\zeta_n)^+$, $d=\varphi(n)/2$, $s_i$ for all conjugates of $s=2+\zeta_n+\zeta_n^{-1}$. For every $n>30$ we have $d\ge6$. Let $A=P^2-sQ$ at an admissible pair. The [half-ideal argument](margin33.md) places every failure in one of at most $(4n^2+1)^d$ classes in $K^\times/K^{\times2}$. Fix a reference pair $R,S$ with $R\ne0$ and $A_0=R^2-sS\ne0$. It may be a previous failure or just $(1,0)$.

**If $A$ and $A_0$ have the same square class**, then at sufficiently large height the determinant $a=R^2Q-P^2S\ne0$ must have many distinct prime divisors. For $d\ge16$ one explicit threshold below forces at least **$98d-1$ distinct primes congruent to $\pm1\bmod n$** in $a$. A higher threshold forces exponentially many. There is no restriction on the prime decomposition of the index. The square class hypothesis holds in particular for any two failures assigned the same twist $z$, since $x^2=zA$, $y^2=zA_0$ give $A/A_0=(x/y)^2$.

This argument controls individual comparisons. A first point in an arbitrary class need not come with a comparison point. Also, an unrestricted determinant can have many prime divisors.

## The precise sign bound

Set $D=|N_{K/\mathbb Q} A_0|$, $B=(DP)^2$, $M=\max(|a|,B)$, $E=4D^2R^2$ and
$$
 \lambda_i=s_i D^2/(R^2-s_i S),\qquad U=4D(R^2+4|S|)^{d-1}.
$$
Each $\lambda_i$ is integral of house at most $U$ by multiplying out the other conjugates. They are distinct and nonzero since $R\ne0$. The identity
$$
 1-\lambda_i a/B=\frac{R^2(P^2-s_iQ)}{P^2(R^2-s_i S)}
$$
is the common variable in all the equations.

Even without equality of classes, take the vector space $\mathcal R$ of subsets $I$ for which $F_I(a/B)$ is square in $K$, where $F_I(X)=\prod_{i\in I}(1-\lambda_i X)$. Addition is symmetric difference. Write $k$ for its binary dimension. Equal classes yield $k=d$. With the seed $(1,0)$ a failure with positive norm and correction one gives at least the full-set relation. This alone gives only $k\ge1$.

Take an integer $u\ge2$, $L=ud$, $J=(2u-1)d$, $C=(16U)^{24u+6}$. Assume
$$
                         M>(EC)^{2J}.
$$
Choose square roots of the individual factors in an algebraic closure. For $I\in\mathcal R$ their product $v_I$ belongs to $K$, because the two roots of its square already do. These products are compatible under multiplication, with the repeated factors appearing once for each repeated index.

Assign the following **weights** to characters of $\mathcal R$.

* At each prime $p$ with $e_p=v_p(a)-v_p(4B)>0$, use every place $w\mid p$ of $K$, with weight $[K_w:\mathbb Q_p]e_p\log p/d$. Take as character value on $I$ the sign comparing $v_I$ with the local power series for $\sqrt{F_I(a/B)}$ having constant term one. The coefficient at order $j$ has denominator dividing $4^j$ by the binomial expansion, giving convergence also at two. Products of the series give the series for products with the same normalization. Thus the signs multiply under symmetric difference.
* At each real embedding use weight $\log(M/|a|)/d$. If $|a|/M\le1/(4U)$ then $M=B$ and use the same power series comparison. Otherwise use the trivial character. The weight in this latter case is small enough to charge to the error bound.

The total weight is
$$
 W=\log M-\log\gcd(|a|,4B)\ge\log M-\log E,
$$
since $\gcd(a,P^2)=\gcd(R^2,P^2)$ by coprimality. Normalize by $W$ to obtain masses $w(\chi)$.

**Claim.** For every nonempty $I\in\mathcal R$,
$$
 \left|\sum_\chi w(\chi)\chi(I)\right|\le 1/u .
$$
The weights and the character at each place are common to every row. We do not select a different set of primes for each relation.

## Auxiliary polynomials with an explicit cost

Fix such an $I$, $h=|I|$, write $f=\sqrt{F_I}$ with constant term one, and put $C_0=16U$. We seek integral polynomials $V,Y$ over $K$ of degrees at most $L,L-\lceil h/2\rceil$ with
$$
                    V-Yf=O(X^J).
$$
There are $N=2L-\lceil h/2\rceil+2$ coefficients, $N-J\ge d/2$. In each coefficient use the integral power basis $1,s,\ldots,s^{d-1}$ with digits $0,\ldots,H$, $H=C_0^{24uJ}$. The input house is at most $C_0^d H$. Send the input to the first $J$ coefficients of $4^J(V-Yf)$. These outputs are integral. In every embedding the coefficients of $f$ of order $j$ are bounded by $2^d(2U)^j$ by Cauchy's estimate at radius $1/(2U)$. Thus each scaled matrix entry is bounded by $2^d(8U)^J$ and each output has house at most $C_0^{4J}H$.

Distinct output tuples differ by at least one somewhere among the $dJ$ real coordinates by the integral norm. Packing unit cubes gives at most $(C_0^{5J}H)^{dJ}$ outputs, fewer than $(H+1)^{dN}$ inputs since $24u(N-J)>5J$. Subtraction gives a nonzero solution of coefficient house $\le C_0^{(24u+1)J}$.

The polynomial $G=V^2-F_I Y^2$ is nonzero since $F_I$ has a simple root. Its coefficients have house at most $C^{2J}$, using the sum of absolute coefficients bounded by
$$
 (1+(1+U)^d)(L+1)^2 C_0^{(48u+2)J}.
$$
It cannot vanish at $a/B$. Strip powers of $X$ and write the fraction in lowest terms. The numerator divides the new constant term and the denominator divides the leading coefficient in $\mathcal O_K$, by the ordinary coprime integer argument. A nonzero multiple of an integer in $\mathcal O_K$ has house at least its absolute value by the norm. One of those two integers has size at least $M/E>C^{2J}$.

## Charge each place to its sign

The elements
$$
 Z_\pm=B^L\left(V(a/B)\pm Y(a/B)v_I\right)
$$
are therefore nonzero algebraic integers. Indeed $B$ is a square and $B^{h/2}v_I$ is integral by squaring. At a finite place of positive weight, the cancelling choice of sign has valuation at least $Je_p$ with $v_w(p)=1$, by the vanishing of the first $J$ coefficients and the denominator bound. The factor $B^L$ costs nothing there.

At each real embedding both magnitudes are $\le C^J M^L$. For the cancelling sign the stronger bound is
$$
                 C^J M^L(|a|/M)^J.
$$
For clarity, the crude bound before absorbing constants is $2(L+1) C_0^{(24u+1)J}(1+U)^{d/2} M^L$ by the degree choices. For $|a|/M>1/(4U)$ it still fits after multiplying by $(4U)^J$, whichever sign is selected. Otherwise $M=B$ and the Taylor tail at radius $1/(2U)$ gives a bound of $2(L+1)C_0^{(24u+1)J}(1+2^d)(2U)^J M^L(|a|/M)^J$.

For each of $Z_+,Z_-$ separately, compare the finite divisibility of its absolute norm with the real upper bounds. The total unnormalized weight assigned to its cancelling sign is at most
$$
                   (L/J)\log M+\log C .
$$
Thus if the two weights are $p,q$, their difference is at most twice that cap minus $W$. Because $2J\ge12u$ for $d\ge6$, the height assumption gives $\log M\ge12u(\log C+\log E)$. The result is $|p-q|\le W/u$, as checked in [Budget33.row](Budget33.lean).

## Consequences and an unconditional application

Orthogonality gives $|2^k w(\chi)-1|\le(2^k-1)/u$ for each character. Thus $u=2^k$ forces every character to occur. A rational prime contributes at most $d$ characters, as does infinity. Also the weight at infinity implies
$$
                       |a|\ge M^{1-d(2^{-k}+1/u)}
$$
since $W\le\log M$. This can exclude a close rational approximation even when there are many prime divisors.

For $k=d$ use one square root in $K$ and all its conjugates for the individual roots. Then the sign vectors are equivariant. The [audit appendix](audit33.md) uses the decomposition groups and Parseval to count only completely split primes. With $u=16d$, $d\ge16$, it gives $98d-1$. With $u=2^d$ it gives at least $(2^d-(d-1)2^{d/2})/d-1$.

Here is one way to get a comparison with $(1,0)$ without assuming a previous failure. For fixed $n$ there is a squarefree integer $\Delta_n$ supported on at most $\lceil d\log_2(4n^2+1)\rceil$ primes such that, whenever $\Delta_n\mid Q$, **any failure has $A$ square in $K$**. Indeed adjoin the square roots of the Galois-stable finite twist list to $K$. Over $K$ each nonsquare on the list has its root negated by exactly half the Galois group. Averaging gives an element negating at least half the remaining nonsquares. Chebotarev over $\mathbb Q$ supplies a fresh rational prime splitting in $K$ with this Frobenius at a chosen place, avoiding 2 and all the twist norms. At this prime, $p\mid Q$ would give $x^2=zP^2$ in the residue field, excluding every negated twist. Repeat until no nonsquare remains. The strict packing bound on the number of nonsquares (one is on the list) gives the asserted count.

For example for $d\ge16$ take $u=2^d$, $R=1,S=0$, $U=E=4$. Above the displayed height threshold every admissible pair with $\Delta_n\mid Q$ and fewer than $(2^d-(d-1)2^{d/2})/d-1$ distinct prime divisors of $Q$ congruent to $\pm1\bmod n$ has a witness. The family is nonempty even with $|Q|$ arbitrarily large. Indeed $n\le8d^2$ by $\varphi(n)^2\ge n/2$ prime by prime, so $\lceil d\log_2(4n^2+1)\rceil\le 1+d(9+4\log_2 d)$, below the displayed lower bound for $d\ge16$ (compare with $2^{d-1}/d-1$ starting at 16). Take powers of $\Delta_n$ or, if it equals one, powers of two. The detector primes here are existential. This does not provide a uniform height cap or force $k=d$ for arbitrary inputs.

[Signs33.lean](Signs33.lean) checks the finite weighted inversion, missing-pattern and second-moment arguments under explicit hypotheses. [Budget33.lean](Budget33.lean) includes the comparison identity, common-twist quotient, weight estimate and numerical count. The polynomial construction, product formula estimates, Galois arguments and application to the specific number field are paper proofs.
