# Weighted dominoes and a uniform bound for multiplicative relations

**Research draft for independent review.** This is a separate argument from the [unweighted classification](manuscript.md). It uses its square-class idea and Laurent polynomial obstruction. It needs neither the divisor sweep nor the sharp coefficient searches. Developed with extensive use of Astra.

## A change that makes a recurrence shorter

Give a domino lying within a column weight $x>0$ and one crossing to the next column weight 1. A tiling contributes the product of its weights. The total weight on a $k$ by $l$ rectangle is $D_k(l;x)$. Put $n=k+1$ and

$$
c_x(u)=x\cos(\pi u)+\sqrt{1+x^2\cos^2(\pi u)},\qquad
I_n=\{j/n:1\le j<n/2\}.
$$

At width eleven the shortest recurrence in the length has order 64 for ordinary counts. At $x=\sqrt5$ it has order **56**. The reason is

$$
c_{\sqrt5}(1/12)=c_{\sqrt5}(4/12)c_{\sqrt5}(5/12).
$$

At every width with $12\mid n$ this gives at least a one-eighth reduction. The exact example and the family below do not depend on the conjectural full classification at $x=1$.

The weighted rectangle product uses $p_l(2x\cos(\pi u))$ for $u\in I_n$, with $p_0=1$, $p_1(w)=w$, $p_{l+2}(w)=wp_{l+1}(w)+p_l(w)$. As in [the unweighted derivation](stanley.md), scaling the within-column edges of the Kasteleyn matrix by $x$ scales the corresponding path eigenvalues by $x$. Pairing opposite eigenvalues gives these factors. For odd width include the parity filter $(1+(-1)^l)/2$. As a check on normalization, at length one and even width the product is $x^{k/2}$.

The bases at each index are $c_x(u)$ and $-1/c_x(u)$, with positive coefficients. Thus the minimum recurrence order over the reals is the number of distinct signed products, with both overall signs available for odd width. We always include all lengths starting at zero.

## 1. Proposed theorem

1. If $x$ is transcendental, the positive factors at **all** rational $u\in(0,1/2)$ are multiplicatively independent. The order is $2^{\lceil k/2\rceil}$ at every width.
2. For **every fixed positive algebraic** $x$ there is an effective integer $B_x$ such that every finite integer multiplicative relation uses only fractions whose reduced denominators divide $B_x$, after cancellation. The bound is independent of the width and of the exponents.
3. Consequently, for every fixed $x>0$, the order divided by $2^{\lceil k/2\rceil}$ depends only on $\gcd(k+1,B_x)$, taking $B_x=2$ in the transcendental case. For the pointwise power $D_k(l;x)^t$ with $t\ge1$, the same holds after dividing by $2^{[2\mid n]}(t+1)^{\lfloor k/2\rfloor}$.
4. For each width only finitely many positive weights shorten the ordinary recurrence. Across all widths the exceptional weights form a **countable dense** set. Thus arbitrarily small changes of a weight can create an exception somewhere, even though at a given width almost every weight has full order.

The general bound below is enormous. It establishes finiteness and periodicity. Computing a small period for a given algebraic weight is a separate problem.

## 2. Generic independence

Take finitely many distinct arguments and put $a_j=\cos(\pi u_j)>0$. Then $\log c_x(u_j)=\operatorname{arsinh}(a_jx)$. No nonzero integer linear combination of these functions is identically zero. With $r$ arguments, the coefficients of $x,x^3,\ldots,x^{2r-1}$ give the Vandermonde matrix on $a_j^2$ up to nonzero row and column scalings.

For a fixed nonzero exponent vector, multiply the expression $\prod_j c_x(u_j)^{e_j}-1$ over all formal choices of signs of the square roots. Negative powers are polynomials in the same square roots since $(\sqrt{1+y^2}+y)^{-1}=\sqrt{1+y^2}-y$. The resulting product is a polynomial with algebraic coefficients, by sign invariance and substitution of the squares. It is nonzero. Indeed changing a sign replaces a factor by its negative reciprocal, so an identically vanishing branch would contradict the logarithm argument above. A finite product of nonzero real analytic functions cannot vanish identically.

Any weight giving this relation is a root of that polynomial. This proves the transcendental assertion and finiteness of exceptional weights for fixed width, since only finitely many differences of subsets occur there.

## 3. Bounding the conductor at an algebraic weight

We give details because the weight can belong to a nonabelian number field. When $x$ is rational, take the auxiliary field $L=\mathbb Q$, the conductor $C=1$ and the multiplier $\Delta=1$ below.

Write $x=a/b$ with $b$ a positive integer and $a$ an algebraic integer. Let $L$ be a finite Galois extension of $\mathbb Q$ containing $a$. Its maximal abelian subfield $E$ lies in $\mathbb Q(\zeta_C)$ for some $C$ by Kronecker–Weber. Choose an $E$-basis $\beta_1,\ldots,\beta_d$ of $L$ consisting of algebraic integers. Put

$$
\Delta=\det\left(\operatorname{Tr}_{L/E}(\beta_i\beta_j)\right)_{i,j}.
$$

This is a nonzero integer of $E$ by separability. Define $\|z\|$ to be the maximum absolute value of a conjugate. Choose an integer
$$
H\ge\max\{1,\|\Delta\|^2(4b^2+4\|a\|^2)^2\},
\qquad R=2H,\quad J=4^{R+4},\quad U=2J.
$$

For each prime $p$ put $e_p=\max(1,v_p(C))$. One possible bound is

$$
B_x=\prod_{p\le U\ \text{or}\ p\mid C}p^{e_p+\lfloor\log_p U\rfloor}.
$$

The choices are effective in principle. One may search cyclotomic fields for inclusion of the fixed field of the commutator subgroup of $\operatorname{Gal}(L/\mathbb Q)$, and use upper bounds for the conjugate magnitudes.

### A square and an integral expansion

Suppose a nonempty relation has support denominator $n$, the least common multiple of the reduced denominators actually used. Set $m=\operatorname{lcm}(2n,C)$, $K=L\mathbb Q(\zeta_m)$, $z_i=\zeta_{2n}^i$ and

$$
d_i=4b^2+a^2(z_i+z_i^{-1})^2.
$$

Each supported $i$ has a different supported partner $j$ such that $Y^2=d_i d_j$ in $K$. Indeed adjoining the square roots over $K$ and averaging logarithms of absolute values against sign characters gives one relation per square class, as in [Section 2.1](manuscript.md#21-a-partner-for-each-index). No singleton is possible since $c_x(i/n)>1$. The element $Y$ is integral and every conjugate of $\Delta Y$ has squared absolute value at most $H$, including at embeddings where $a$ is nonreal.

Let $M=\mathbb Q(\zeta_m)$. Since $L\cap M=E$, the chosen basis is still a basis over $M$ for $K$, and its trace matrix from $K$ to $M$ is unchanged. Taking traces of $Y\beta_i$ gives integral elements of $M$. Solving the linear system by the adjugate gives

$$
\Delta Y\in\sum_i\beta_i\mathcal O_M.
$$

This fixed multiplier is what permits a coefficient bound uniform in $m$, even at primes ramified in $L$.

### Sparse coefficients

If $n\nmid B_x$, choose an excessive prime $p$ and now choose $i$ prime to $p$, possible by the least common multiple condition. Use its partner and the expansion just proved. Put $f=v_p(m)$, $\xi=\zeta_{p^f}$. Use one of these two cases.

* If $p>U$, $p\nmid C$ and $f=1$, set $N=p$. This is the first-power case.
* Otherwise set $N=p^{f-e_p}$. Here $N>U$ by excess. Indeed at a prime included in $B_x$ its allowed exponent has been exceeded, and at an omitted prime with $f>1$ we have $p>U$ and $e_p=1$.

In both cases $N>U$, $C\mid m/N$ and $v_p(2n)=f$. Put $F=L\mathbb Q(\zeta_{m/N})$. Splitting the coprime parts of $2n$ gives $z_t=u_t\xi^{h_t}$ for a root of unity $u_t\in F$, with $p\nmid h_i$.

The extension $K/F$ has the same degree as $M/\mathbb Q(\zeta_{m/N})$ since both cyclotomic fields contain $E$. The ring of integers of $M$ is generated by $\zeta_m$, so the preceding expansion and $\xi^N\in F$ give

$$
\Delta Y=\sum_{s=0}^{N-1}y_s\xi^s,\qquad y_s\in\mathcal O_F.
$$

For the second case the powers form a basis. Extending each embedding of $F$ gives all $N$ choices of the image of $\xi$, differing by $N$th roots of unity. Orthogonality gives $\sum_s M_2(y_s)=M_2(\Delta Y)\le H$, where $M_2$ denotes mean squared absolute value over embeddings. Every nonzero algebraic integer has $M_2\ge1$ by its norm.

In the first-power case the only dependence is the sum of the $p$ powers. The extensions omit the image 1. Thus

$$
\sum_{s<t}M_2(y_s-y_t)=(p-1)M_2(\Delta Y)\le(p-1)H.
$$

If the largest multiplicity of a coefficient equals $b_0$, there are at least $p(p-b_0)/2$ unequal pairs. Subtract a most frequent coefficient from all coefficients. There remain at most $2H=R$ nonzero coefficients. In both cases this bound suffices.

### A simultaneous short lift

Group the identity $(\Delta Y)^2=\Delta^2d_i d_j$ by exponent modulo $N$, moving powers of $\xi^N$ into coefficients. In the basis case the groups agree separately. In the first-power case their discrepancies are constant, and at most $R^2+9<N$ groups can be used. Thus the common discrepancy is zero.

Take the occupied residues together with $\pm A,\pm B$ for $A=h_i+h_j$, $B=h_i-h_j$ modulo $N$. There are at most $R+4$ such residues. For $q=0,\ldots,J$, place the vector of fractional parts of $qs/N$ over these residues into boxes of side $1/4$ in the unit cube. Two vectors share a box. Their positive index difference $q_0\le J$ gives centered residues $w_s$ of $q_0s$ with $|w_s|<N/4$. No invertibility of $q_0$ is required.

Two sums of two slots which agree modulo $N$ have equal lifted sums, since the difference has magnitude below $N$. Opposite slots have opposite lifts, with weight zero at the center. The right side uses only sums of two main slots, representing the constant by an opposite pair. In particular $u=w_A+w_B$ is nonzero, since $2h_i$ has additive order at least $N/2>J$.

Set $v=w_A-w_B$, $D=2+4b^2/a^2>2$ in the chosen real embedding. Dividing the lifted square by $\Delta^2a^4$ shows that

$$
(D+z_i^2 X^u+z_i^{-2}X^{-u})
(D+z_j^2 X^v+z_j^{-2}X^{-v})
$$

is a Laurent square. A nonconstant factor with exponent $u$ has exactly $2|u|$ simple nonzero roots, since $T^2+DT+1$ has two distinct nonzero roots. If $v=0$ its factor is a positive constant, impossible. Otherwise the two root sets must coincide, so $|u|=|v|$. Clearing negative powers gives proportional polynomials, and their common middle coefficient $D$ makes them identical. At $X=1$ this contradicts the strict decrease of $\cos^2(\pi t)$ on the half interval. This proves the support bound.

### Periodicity

Write $g=\gcd(n,B_x)$. Any equality of absolute products of $t$ copies gives an integer relation, so the counts of each positive choice outside $I_g$ must coincide. Such counts vary independently from 0 to $t$. Each assignment gives a scaled copy of the products at $g$ and the copies have disjoint absolute values. The sign rule is unchanged since $B_x$ is even. For $g=1,2$ interpret the empty list of positions as one product with the overall sign supplied when $g$ is even. Thus normalization cancels all outside choices. This gives one common period for every $t$ and a rational natural density of widths exhibiting a reduction for each fixed weight.

## 4. Exceptional weights are dense

For $0<u<v<w<1/2$ write $A,B,C$ for the corresponding positive cosines. If $A>B+C$, the equation $c_x(u)=c_x(v)c_x(w)$ has exactly one positive solution. Taking hyperbolic sines gives

$$
A=B\sqrt{1+x^2C^2}+C\sqrt{1+x^2B^2}.
$$

The right side increases strictly from $B+C$ to infinity. Squaring and simplifying at the unique solution gives

$$
x^2=\frac{(A^2-(B+C)^2)(A^2-(B-C)^2)}{4A^2B^2C^2}.
$$

Given any target $x_0>0$, choose $B>C>0$ small enough that the right side of the preceding hyperbolic-sine equation at $x_0$ is less than 1. Use that value for $A$. Approximate the three resulting angles divided by $\pi$ by rational numbers on a common grid with even denominator, preserving the strict inequalities. By the formula the resulting weights tend to $x_0$. Each grid admits an overall sign and the triple merges two absolute choices out of eight. Hence even weights giving at least a one-eighth reduction somewhere are dense. Countability follows from Section 2.

For example, take $u=1/n$, $v=1/2-2/n$, $w=1/2-1/n$ for even $n\ge10$. The inequality already holds at 10 and strengthens thereafter. The unique weights increase to infinity since $A$ increases to 1 and $B,C$ decrease to zero. At $n=12$, substituting $\cos(15^\circ),1/2,\sin(15^\circ)$ gives $x^2=5$.

## 5. Direct check at width eleven

Run [extensions.js](extensions.js) with Node.js. The program generates 129 terms by filling one column at a time. It computes the rank of the leading 65 by 65 Hankel matrix modulo 10,009. The ranks are 64 at weights 1 and 2, and 56 at both roots of 5, namely 4070 and 5939, in the prime field.

Every term is an integer polynomial in the weight. A nonzero minor after substitution in the finite field proves a nonzero minor before reduction in the corresponding number field. The general expansion gives the upper bound 64, and the three-factor identity at √5 reduces this to 56. Thus the lower bounds are sharp. No exhaustive search for algebraic weights was used.
