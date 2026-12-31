# Saving the final difference with three or more index primes

**Proof draft for independent review.** Ian Doxsee used Astra 6.3 extensively. We use the notation and written inputs of [the block reflection argument](block-reflection.md). This proof treats the boundary of the [one-coordinate test](local-reflection.md). The example $K=15$ shows why that boundary needs care.

Let $K=pR$ be odd squarefree with $p\ge13$ prime and $R$ divisible by at least two primes. Let $s$ be $-1$ at $p$ and 1 at the remaining primes. We claim the stronger conclusion
$$
                    \delta_s T_K(x,u)\ne0\quad\text{for some }x,u .
$$
The previous reflection argument only proved $\delta_s f\ne0$ for the underlying function $f(t)=j(t,1)$. Taking one further difference could in principle erase this.

For any list $L$ of units, retain $e_t$ from [the one-coordinate test](local-reflection.md). The improved sufficient condition for a nonzero test is
$$
                   \sum_{t\in L}2^{-e_t}\le \tfrac12 .
$$
Indeed, with $b=v_2(p-1)$ and $g$ generating the local subgroup of order $2^b$, each $\delta_t$ divides $\delta_g^{2^{b-e_t}}$. Thus the product divides $\delta_s$ itself under this inequality. Apply it directly to the functions $T_K(\cdot,u)$.

**Example.** For $D=3$ take 97 and at least two other distinct odd primes, all of those others different from 1 modulo 8. The orders at 97 of both 2 and 3 are 48. At all the other primes the orders have two-part at most four, whenever defined. Thus $e_2,e_3\ge2$, omitting 3 if it already divides the index. The cost is at most $1/2$, whereas the earlier test added $1/32$. For instance $K=97\cdot5\cdot13$ attains the new boundary. This covers arbitrary exponents by projection, subject to [the Lucas hypotheses](peeling.md).

## The possible error term

Use $F(x,z)$ in the chart $c/e$, where $x$ is the projective coordinate at $p$ and $z$ consists of the remaining projective coordinates. Suppose $\delta_s T_K$ vanishes. By $T_K(2t,u)=f(ut)+f(t)$, the difference $f(st)+f(t)$ is constant on each gcd class. The factor move from [Mixed digits, §2](mixed-digit.md) therefore gives, at all finite nonzero $x$,
$$
                    F(-x,z)+F(x,z)=E(z),
$$
where $E$ depends only on the set of slots of $z$ at zero **or** infinity, without distinguishing the two. At $x=0,\infty$ the difference is zero. In particular $J(x,z)=F(x,z)+F(2x,2z)$ is unchanged by negating $x$.

As before let $\tau z=z/(1+z)$ and $V_x(z)=F(x-1,z)+F(x+1,z)$. Compare the four-term relations at $x$ and $-x$. For $x\ne0,\pm1$ finite this gives
$$
         V_x(z)+E(z)=V_{1/x}(\tau z)+E(\tau z).
$$
Thus $V_x+E$ is invariant under $\tau^2$, hence under $\tau$. For the special positions one has
$$
 V_0=E,\qquad V_1(\tau z)=V_1(z)+E(z),\qquad V_{-1}=V_1+E .
$$
At $x=1$ only one of the two negated arguments contributes the error, since $1-1/x=0$.

For $a\ne0$ define $\lambda(a)$ as the parity of the least positive residue of $a/2$ modulo $p$. Traverse the nonzero residues in order $2,4,\ldots,2(p-1)$ modulo $p$. Consecutive terms have opposite $\lambda$ and their midpoint avoids $\pm1$. Summing the comparisons above, for finite nonzero $a,b$ the function
$$
 F(a,z)+F(b,z)+(\lambda(a)+\lambda(b))E(z)
$$
is invariant under $\tau$. The swap identity $F(a,z)=F(2/a,2/z)$ gives an upper-shear invariant version with $\lambda(2/a),\lambda(2/b)$ instead, because $E(2/z)=E(z)$.

## Why the two coefficients disagree

For $p\ge13$, $\lambda(a)+\lambda(2/a)$ cannot be constant. Indeed $\lambda(a)$ tests the upper half for $x=a/4$, and $\lambda(2/a)$ does the same for $1/(8x)$. Constancy would put every $1/(8x)$ for lower-half $x$ into a fixed half.

Write $L=\lfloor\log_2 p\rfloor$. Take $x=2^k$ for $0\le k<L$. For $m=k+3$, the least positive residue of $2^{-m}$ is $(1+h_m p)/2^m$ where $h_m$ represents $-p^{-1}$ modulo $2^m$ between 0 and $2^m-1$. Its half is determined by the top bit of $h_m$, which is odd. Thus bits 2 through $L+1$ of $-p^{-1}$ must all agree, leaving only $c=\pm1,\pm3$ modulo $2^{L+2}$. The choices $\pm1$ are excluded by $0<p-1<p+1<2^{L+2}$.

Now take $x=3,6$, both in the lower half. For the denominators $3\cdot2^m$ with $m=3,4$, the corresponding numerator parameter $h$ lies in $[0,3\cdot2^m)$ and satisfies $h\equiv-p^{-1}\bmod 3\cdot2^m$. Write $h=c+l2^m$. If $c=3$ we require the lower half, forcing $l=0,1$. If $c=-3$ we require the upper half, forcing $l=2,3$. Since $3\nmid h$, only 1 in the first case and 2 in the second remain. But then $h\bmod3$ changes with $m$, a contradiction.

## Why the error cannot hide the mixed term

Choose $a,b$ giving different coefficients in the two shear comparisons. Adding them writes $E$ as a sum of a lower-shear invariant and an upper-shear invariant. The first depends only on the set $Z$ of zero slots and the second only on the set $I$ of infinite slots, by CRT on the remaining coordinates. Hence $E=e(Z\cup I)=l(Z)+u(I)$ for all disjoint $Z,I$. Taking either set empty gives
$$
 e(Z\cup I)=e(Z)+e(I)+e(\varnothing).
$$
Thus $E$ is a constant plus a sum of single-coordinate functions. Because $R$ has at least two primes, it is zero in the quotient by sums of functions **missing a coordinate** of $R$.

Work in this quotient, which is preserved by all coordinatewise projective transformations. Every $V_x$ is now invariant under $\tau$, including at $\pm1$. As in [the reflection proof](block-reflection.md), all finite differences $F(a,z)+F(b,z)$ are lower-shear invariant. For $a,b$ nonzero they are upper-shear invariant too by swap. The quotient has no nonzero simultaneous invariants by [Mixed digits, §2](mixed-digit.md). Explicitly it is the tensor product of the individual function spaces modulo constants. Powers of the shears isolate any one coordinate. A fixed class in that factor lifts to a function changed by a constant under either shear. Each such constant vanishes by odd order, and transitivity leaves only constants.

Hence $J(a,z)$ has one common class for $a\ne0,\infty$. Its class at infinity equals its class at zero by the infinity sum rule, as $p-1$ is even. Now $J(0,z)+J(1,z)$ is lower-shear invariant in the quotient, since scaling by two normalizes those shears. By inversion of $J$ and the equality of the zero and infinity classes it is also upper-shear invariant. Thus it vanishes in the quotient. All affine $J(a,z)$ therefore have the same class. Subtract $J(1,z)$ to see that $J$ is a sum of functions each missing at least one coordinate of $K$, contrary to the [mixed-digit theorem](mixed-digit.md).

This is a written proof. It does not exclude arbitrary odd-order periods or treat $R$ prime.

[The checker](audit_boundary.py) found a nonconstant difference on a gcd class for all 529 eligible choices of $(K,p)$ with $K\le5000$, directly from the floor sums. The parity function in the lemma was constant only at 3, 5 and 11 among odd primes through 20,000. At $K=6305$ the four bits for $x=u=3$ and shifts $1,2,3,6$ are $1,1,0,1$. The proof above is independent of these finite checks.
