# An explicit support bound for quarter signs

**Proof draft for independent review.** Ian Doxsee used Astra 6.3 extensively. These are written arguments with elementary finite checks, not a formalization. The Lucas application uses the separate [common quarter argument](common-quarter.md).

For an odd prime $q$ write $G=(\mathbb Z/q)^\times/\{\pm1\}$ and $Q(j)=[\cos(2\pi j/q)<0]$. Suppose that $r\ge2$ distinct translates $Q(a_i j)$ sum to zero in characteristic two. Then
$$
                      q\le(4r-6)^{r/2}.                  \tag{1}
$$

## The determinant argument

Extend $Q$ by zero at the origin. In characteristic two, for each nontrivial $q$th root $Y$,
$$
            \sum_{j\bmod q} Q(j)Y^{4j}=\frac1{Y+Y^{-1}}.
$$
Indeed the support is $q/4<j<3q/4$. The geometric sum has numerator $Y+Y^3$ and denominator $1+Y^4$ for either odd residue of $q$ modulo four. Set $b_i=a_i^{-1}\bmod q$. Applying the transform and clearing denominators gives
$$
          \sum_i\prod_{j\ne i}(Y^{b_j}+Y^{-b_j})=0.
$$
At $Y=1$ the same equation holds since $r\ge2$. The $q$ roots are distinct. Thus all coefficients after reducing exponents modulo $q$ vanish.

Pair the individual expanded terms with equal exponents modulo $q$. Each pairing is one integral linear equation on $b$ modulo $q$, given by the difference of two sign vectors with a single omitted coordinate in each. For equal omitted coordinates divide by two. Every resulting row has squared Euclidean norm at most $4r-6$ since different omissions give two entries of magnitude one and the others at most two. Call the matrix $A$.

Suppose $q>(4r-6)^{r/2}$. Every nonzero minor of $A$ remains nonzero modulo $q$ by Hadamard, so its rank is unchanged. The rational kernel cannot lie in any hyperplane $b_i=0$ or $b_i=\pm b_j$, since adjoining that hyperplane's row would then preserve the rational rank and hence also the rank modulo $q$, contrary to our original labels. A finite union of proper subspaces cannot cover a vector space over the rationals. Thus one rational kernel vector has nonzero, pairwise distinct absolute coordinates.

Use these rational coordinates to evaluate all paired exponents without modular reduction. They must now be equal within each pair. Yet the largest exponent occurs once, by omitting the smallest absolute coordinate and choosing every other sign to give a positive summand. This contradiction proves (1).

## A largest prime with no need to evaluate its sign polynomial

Let $q\ge7$ be the largest prime of the odd index part $m$. Assume every outside prime in $S$ is smaller than $q$. Write $h=(q-1)/2=2^e d$ with $d>1$ odd and $r=2^{e+\omega(d)}$. In $G$, let $H$ be the subgroup of order $2^e$ and choose $g_p$ of order $p$ for each prime dividing $d$. Then
$$
             \sum_{h'\in H}[h']\prod_{p\mid d}(1+[g_p])Q
$$
is a sum of exactly $r$ distinct translates. It is nonzero if $q>(4r-6)^{r/2}$. It is also nonzero for **every $r\le8$** by [the finite check](check_sparse_quarter.py) of the smaller primes allowed by (1). The check found a nonzero bit at an argument at most 23 in each of the 11,664 necessary cases.

Collapse the cosine polynomial along $H$ by summing over the fibers to $G/H$. The preceding sum is precisely the inflation of this collapse after the odd-order differences. Fourier inversion on the odd group shows that there is a faithful character $\chi$ of $G/H$ at which the collapsed polynomial is nonzero. If $-1$ is a power of two modulo $d$, Frobenius gives nonvanishing also at $\chi^{-1}$.

For clarity, the direct condition in the rest of the argument is just that a faithful inverse pair is nonzero. This may hold even if the Frobenius condition fails. Let $g$ generate $G$, write $P(X)=\sum_{i=0}^{h-1}Q(g^i)X^i$, and put $\omega=\chi(gH)$. At $\omega$, $P(X)P(X^{-1})$ is a unit in the local factor of $X^h-1$ of length $2^e$. This product records the autocorrelation $T_q(2x,q+2)$, since the sine unit with those arguments has sign $Q(xj)$. Projection from $m$ to $q$ adds a difference for each prime dividing $m$ other than $q$, by inclusion-exclusion as in [the repeated prime argument](last-kernel.md).

Each multiplier $t$ in the list consisting of 2, the other index primes and the outside primes contributes a factor $1+X^{k_t}$, where $g^{k_t}$ represents $t$ up to sign. This factor is a unit at $\omega$ unless $t\in H$. For $t\in H$ of order $2^j>1$ its multiplicity there is $2^{e-j}$, directly from $v_2(k_t)=e-j$. Thus whenever
$$
           \sum_{t\in H}2^{e-j_t}<2^e
$$
over this list, the common test succeeds. There are no identity multipliers under our size assumptions.

For $q\equiv3,7\pmod8$ the subgroup $H$ is trivial. For $q\equiv5\pmod8$ there is at most one order-two multiplier since its residues are opposite square roots of $-1$ and only one of those is odd. The multiplier 2 has order greater than two for $q\ge7$. Thus for these three congruence classes the last inequality is automatic. For example it is enough that $-1$ be a power of two modulo $d$ and that either $q>(4r-6)^{r/2}$ or $r\le8$. This does not assert infinitely many primes with a specified factorization of $d$.
