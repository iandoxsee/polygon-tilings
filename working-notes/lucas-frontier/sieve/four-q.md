# An extra binary layer at conductor four times a prime

**Proof draft.** Use [the common reduction](third-power.md) with $8\mid n$, so $4q\mid t$. Write $a,b_0$ for the characteristic roots, $x=b_0/a$. Let $N=4q$, $k=m/(2q)$ odd and $s=t/2$, so $n=Nks$. Set $L=\mathbb Q(\zeta_N)^+$ with group $G'=G\times C_2$, choosing representatives square modulo $q$. The first factor is the odd subgroup of inertia at $q$. In fact $q$ is totally ramified in $L$ since the inertia image has order $q-1$.

## 1. Project the comparison

With $\lambda_i=\zeta_N^i+\zeta_N^{-i}$ use
$$
 F_i(X)=\prod_{u=\pm i}\prod_{\operatorname{ord}(\xi)=k}
         (1-\zeta_N^u\xi X),\quad D_i=a^{2s\varphi(k)}F_i(x^s),\quad
 Z=-\frac{P^2-Q(2+\lambda_1)}{1+c_0\lambda_1},
 \qquad c_0=\pm1,\quad c_0\equiv Q\bmod4 .
$$
We have $\prod D_i=C_n$ since every prime of $s$ divides $Nk$. As in [the second conductor proof](second-conductor.md), ratios along $G$ have even valuations and are local squares at $q$. Outside $q$ the factors are disjoint away from the index primes, and no smaller index prime can support the product since the reduced order retains $q$. At two the reduced ratio of the roots has order three. The denominator of $Z$ is the unit $E_3$ or its translate by $\zeta_N\mapsto-\zeta_N$, and $Z\equiv1\bmod4$.

At odd prime divisors of $Z$ away from $q$, $x$ reduces to $\zeta_N^{\pm1}$. Since $2q\mid s$, $x^s=\pm1$. Both $F_i(1)/F_j(1)$ and $F_i(-1)/F_j(-1)$ are squares of real units. Indeed expand over $e\mid k$ as in [the basic comparison](original-angle.md), using ratios of $2\pm\lambda_{ei}$. For the plus sign add $2q$ to each exponent, preserving coprimality with $4q$. Each quotient is a square of a sine unit by taking odd lifts. Hilbert reciprocity gives positive products on $f'I_G\mathbb F_2[G']$, with $f'$ the signs of $Z$.

Use $\zeta_q=\zeta_N^4$ and $\eta_j=\zeta_q^j+\zeta_q^{-j}$. The two lifts have opposite traces. Since $i$ is odd, $\zeta_N^{2i}=-\zeta_q^{i/2}$, so $\lambda_i^2=2-\eta_{i/2}$. Taking the relative norm of $Z$ gives
$$
 -\frac{a^4+b_0^4+Q^2\eta_{1/2}}{1-\eta_{1/2}} .
$$
Thus the projection of $f'$ is a translate of the row $f_2^-$ of the common reduction, nonzero on $V$. The norm of $1+\lambda_1$ is $\eta_{1/2}-1$. Since $\eta_j-1=(1+\eta_{2j})/(1+\eta_j)$, its reversed signature survives on $V$ by $\chi(h_2)\ne1$ and $\chi(R_3^*)\ne0$.

## 2. Recover squares

The corresponding summand in $\mathbb F_2[G']$ is $B=V[X]/(X^2)$ with the involution acting by $1+X$. Both $f'$ and the reversed signature just found are units in $B$ because their reductions modulo $X$ are nonzero. Thus all subsets of $B$ give positive products, and they give squares by [the second conductor argument, §2](second-conductor.md#2-one-more-binary-layer).

One detail changes. [Polarization](polarization.md) was written for odd conductors. Here its auxiliary field is $F=\mathbb Q(\zeta_{4q})=L(i)$, imaginary quadratic over $L$, so disjoint over $L$ from the totally real ordinary class field. The only nontrivial class killed in $F$ is $-1$. Differences of sign bits kill this class. The auxiliary prime splits in $F$, hence is $1\bmod4q$, and the same norm-one unit made with $E_3$ works since its index is odd and prime to $4q$. The polarization proof therefore gives the required annihilation after multiplication by $1+g^2$ for a generator $g$ of $G$, invertible on $B$. The unit multiplicity and half-ideal steps use only the odd subgroup, exactly as at $pq$.

## 3. The linear coefficient at two

The $(b+1)^2$ subsets have roots in a common field of degree at most $2b$, since the odd kernel of the action fixes the roots. The [Gram argument](second-conductor.md#3-the-degree-cost-is-now-linear-in-b) gives a nonempty subset with absolute sign bias $\gg_Q 1/\sqrt b$. We must check the linear coefficient before applying the height estimate. Primitive powers at conductor $4q$ do not form an integral basis.

If the subset is not invariant under the involution, the linear coefficient is $-\mu(k)$ times a sum of $\lambda_i$. Modulo a prime over two, both lifts give the same trace, and distinct pairs give distinct pairs of opposite exponents modulo $q$ after a common rescaling. The surviving sum is nonempty. Some dyadic prime sees a nonzero sum, since the nontrivial powers of $\zeta_q$ form an integral basis at the odd conductor and two is unramified there. Explicitly $\zeta_{4q}$ is a fourth root of unity times a fixed primitive $q$th root, and the fourth root reduces to one at all these primes.

If invariant, multiply the two opposite lifts first. The resulting factors are exactly the $q$-level polynomials with cofactor $2k$ evaluated at $X^2$, up to the permutation $i\mapsto i/2$, since squaring permutes the primitive $k$th roots. Their linear coefficient in the new variable is a unit somewhere by the same basis argument. The series with constant term one is unchanged after substitution, so the bias persists.

The [uniform height estimate](odd-return.md#4-uniform-height-estimate) gives $s\ll_{P,Q} b\varphi(m)$ in either case since the degree is at most $2\varphi(m)$. This contradicts the common reduction.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and tests. The proof relies on linked arithmetic drafts and is not verified end to end in Lean.
