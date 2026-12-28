---
title: "Exact recurrences for orientation moments of the rectangular dimer model"
author: "Ian Doxsee"
subtitle: "Research draft for independent review"
geometry: margin=0.9in
fontsize: 11pt
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. From counts to an observable

In a perfect matching $T$ of a $k$ by $l$ rectangle let $V(T)$ be the number of vertical dominoes, along the side of length $k$. Give each vertical domino weight $x>0$ and each horizontal domino weight one. We include $l=0$. Write
$$
 Z_l(x)=\sum_T x^{V(T)},\qquad
 M_{r,l}(x)=(x\partial_x)^r Z_l(x)=\sum_T V(T)^r x^{V(T)}.
$$
Here $M_{0,l}=Z_l$. On a tileable board with probabilities proportional to the weights, the mean is $M_1/Z$ and the variance is $M_2/Z-(M_1/Z)^2$. In particular the variance is the response of the mean to the field $h=\log x$.

Let $Q_{k,x}(z)$ denote the reduced denominator with constant term one of $\sum_{l\ge0} Z_l(x)z^l$. Denominators and recurrences here are over the reals and include all lengths. At rational weights the sequences are rational and the same minimal orders hold over the rationals.

**Proposed theorem 1.** For every $k\ge2$ and integer $r\ge0$, the reduced denominator of the generating function of $M_{r,l}(1)$ is exactly
$$
                         Q_{k,1}(z)^{r+1}.
$$
In particular its minimum recurrence order is $r+1$ times the ordinary minimum order. This assertion is independent of the proposed all-width formula for that ordinary order. It uses a classical result of Ljunggren [4] and two small Pell computations. The statement concerns the unnormalized moments. We make no such recurrence claim for ratios of them.

**Example.** At width 13 the known ordinary order is 112 [3]. The total number of vertical dominoes, summed across all tilings, has order 224. The sum of their squared counts has order 336. We will also see why this width behaves differently at rational $x\ne1$.

**What makes equality difficult?** Differentiating a moving simple pole gives an upper bound. At the chosen weight several branches can meet and their leading terms could cancel. We prove that at least one independent radical survives in every group of branches. Width six requires a separate argument.

# 2. A criterion at any fixed weight

Put $n=k+1,\ s=\lfloor k/2\rfloor$, $A_j=2\cos(\pi j/n)$ for $1\le j\le s$. Define
$$
 d_j=4+x^2 A_j^2,\qquad c_j=(x A_j+\sqrt{d_j})/2,\qquad
 w_j=x\partial_x\log c_j=\frac{x A_j}{\sqrt{d_j}} .
$$
The weighted Kasteleyn–Temperley–Fisher formula [1] gives
$$
 Z_l(x)=\prod_{j=1}^s
 \frac{c_j^{l+1}-(-c_j^{-1})^{l+1}}{c_j+c_j^{-1}}
$$
with an additional factor $(1+(-1)^l)/2$ for odd $k$. Indeed scaling vertical edges multiplies the width-path eigenvalues by $x$. Pairing opposite eigenvalues in the length direction gives the tridiagonal determinant with diagonal $xA_j$ and off-diagonals $\mathrm i$. Its length recurrence has characteristic roots $c_j,-1/c_j$ and initial values $1,xA_j$. This also fixes the orientation convention at length one.

Write the expansion as $\sum_b a_b(x)\lambda_b(x)^l$. A branch chooses one of the two roots in each position. Write $\epsilon_j=1$ for $c_j$ and $-1$ for $-1/c_j$. For odd width give each product both overall signs, each with half the coefficient. All coefficients are positive, with
$$
 a_b=\frac{|\lambda_b|}{2^{[k\ {\rm odd}]}\prod_j\sqrt{d_j}},
 \qquad \frac{x\partial_x\lambda_b}{\lambda_b}=\sum_j\epsilon_j w_j .
$$
A group $G$ consists of all branches with equal **signed** value $\lambda$ at the chosen weight. Their coefficients there coincide. Differentiating before specializing yields $\lambda^l$ times a polynomial in $l$ of degree at most $r$, with leading coefficient
$$
                  \sum_{b\in G}a_b\left(\sum_j\epsilon_j w_j\right)^r .       \tag{1}
$$
If this is nonzero for every group, the denominator is $Q_{k,x}^{r+1}$. Indeed a degree-$r$ polynomial times $\lambda^l$ has a pole of order $r+1$ at $1/\lambda$, and other groups are analytic there.

**Single-position criterion.** Suppose there is an involution of the field of the radicals over $\mathbb Q(x,\zeta_{2n})$ which changes the sign of just one $\sqrt{d_i}$. Then the denominator assertion holds for every $r$ at this $x$.

To prove it, equality of absolute products implies a relation among the $c_j$. Applying the involution and dividing shows that the exponent of $c_i$ in this relation must be zero, since $c_i>1$ is taken to $-1/c_i$. Thus the sign $\epsilon_i$ is common to every member of a group. No individual slope $\sum_j\epsilon_j w_j$ vanishes, since the involution changes the sign of the $i$th term alone.

For even $r$ this suffices. For odd $r$, write the slopes as $b_j+t$ with common $t=\epsilon_i w_i\ne0$ and with $b_j$ fixed by the involution. If their $r$th powers summed to zero, conjugation would also give $\sum_j(b_j-t)^r=0$. This contradicts strict monotonicity of the real odd power. The common nonzero amplitude factors out of (1) before conjugation. This proves the criterion.

# 3. Finding one position at the ordinary weight

For rational $x=2H/P$ in lowest parameter terms, take coprime positive $H,P$. We may replace $d_j$ by the same square class
$$
                D_j=P^2+H^2(2+\zeta_n^j+\zeta_n^{-j}) .
$$
Group the positions by the reduced denominator $m$ of $j/n$. Their product in the block is $\Phi_m(\alpha,\beta)$, where the roots have sum $P$ and product $-H^2$, by pairing opposite exponents. Here and below $m>2$.

**Separation lemma.** If an odd prime $\ell\nmid n$ occurs with odd valuation in this product, every position in that block has an independent sign change as above. Indeed $\ell\nmid H$. In the cyclotomic field $\ell$ is unramified and $\zeta_n$ retains its order. At any prime over $\ell$, two vanishing $D_i,D_j$ would force the same trace and hence $i\equiv\pm j\bmod n$. Thus just one position has odd valuation there. Its square class is independent of all the others. The multiquadratic sign criterion gives the desired involution, and conjugating moves the position through the block.

At $x=1$ use $P=2,H=1$. Write $P_j$ for the Pell numbers in this paragraph. If $n$ has an odd prime factor, take its largest one $q$. When $q\ne7$, the block at $q$ has product $P_q$, an odd integer. It is nonsquare. In fact $(1+\sqrt2)^q=X_q+P_q\sqrt2$ gives $X_q^2+1=2P_q^2$. Ljunggren's theorem [4] allows a square $P_q$ only at indices 1 and 7 among odd positive indices. Also $q\nmid P_q$, by expanding the binomial modulo $q$. Choose an odd-exponent prime $\ell$ of $P_q$. The ratio of the characteristic roots modulo $\ell$ has order $q$ and hence $q\mid\ell\pm1$ by Frobenius. Since $\ell$ is odd this gives $\ell>q$. It cannot divide $n$.

The remaining choices are short.

* For $n$ a power of two, $n\ge4$, take $m=4$ with product 6 and prime 3.
* If $q=7$ and $5\mid n$, take $m=5$ with product 29. If $3\mid n$ and $5\nmid n$, take $m=3$ with product 5.
* If $q=7$ and $2\mid n$, take $m=14$ with product $P_{14}/(2P_7)=239$.
* For $n=7^b,\ b\ge2$, take $m=49$. Then $P_{49}/P_7=293\cdot40710764977973$ with 293 prime and not dividing the second factor.

Finally $n=7$ has just three positions and no equal signed products. A nontrivial signed collision would have to change exactly two choices, impossible for distinct $c_j>1$. Write $a_j=\log c_j$. The known identity $a_1=a_2+a_3$ [3] implies $w_1=\tanh(a_2+a_3)<w_2+w_3$ and $w_1>w_2>w_3>0$. No signed sum vanishes. This proves theorem 1.

# 4. A classification of rational weights on some infinite families

**Generic weights, without arithmetic inputs.** For each fixed width the full order $2^{\lceil k/2\rceil}$ and the exact moment formula hold off a finite set of algebraic weights. Indeed for any nonzero vector $e$ with entries in $\{0,1,-1\}$, $\sum e_j w_j$ is a nonzero algebraic function of $x$. Its first $s$ odd Taylor coefficients at zero are nonzero row multiples of $\sum e_j A_j^{2i+1}$ for $0\le i<s$ (the sums themselves may vanish). The Vandermonde matrix on the distinct $A_j^2$ is invertible. Consequently $\prod c_j^{e_j}$ cannot be identically one, by logarithmic differentiation. Both kinds of exceptional equality have finitely many solutions, by the constant term of a minimal polynomial after clearing denominators. This also explains why finding the *specific* exceptional weights is the arithmetic part of the problem.

**Proposed theorem 2, using [5–7].** Let $x>0$ be rational and $n=k+1\ge3$. Suppose either

* $n=2^a3^b7^c$ with $a,b,c\ge0$, or
* $n=2^a q^b$ with $a\ge0,b\ge1$ and $q$ one of $11,13,17,19$.

Then the order is
$$
 \deg Q_{k,x}=2^{\lceil k/2\rceil}
 \begin{cases}
  7/8 & x=1\text{ and }14\mid n,\\
  1 & \text{otherwise}.
 \end{cases}
$$
At every such weight the denominator for moment $r$ is $Q_{k,x}^{r+1}$. In particular at widths $13,27,41,55,\ldots$ within these families the ordinary model is the **unique** positive rational specialization with a shorter recurrence.

**Removing the large blocks.** In the first family, set aside blocks with
$$
                    m\in\{3,4,6,8,12\}.
$$
Use [5] for $7,9,14,16,18,24,28,36$ and the multiples in its two tables. These cover all other divisors with at most one odd prime factor. For example for $2^i3^j$ with $j>0$ use 9 or 18 when $i\le1,j\ge2$, 36 when $i\ge2,j\ge2$, and 24 or 48 when $i\ge3,j=1$. Divisors containing both 3 and 7 are covered by [7]. For the second family use 16 and its powers-of-two multiples in [5], then [6,7] for all blocks containing $q$.

Except for $m=7,x=1$ and $m=18,x=4$, these inputs give a primitive divisor $\ell$ of odd multiplicity in $U_m$ and hence in its block product. The ratio of the roots has order $m$ modulo a prime over $\ell$, so $m\mid\ell\pm1$. In the first family this implies $\ell>7$ for the blocks under consideration ($m=7$ or $m\ge9$). In the second family $\ell$ is odd and cannot equal $q$ if $q\mid m$. For a pure power of two in the second family one must take some care. First separate the blocks containing $q$, then compare the remaining products in the **smaller** field for $2^a$ alone. Here any odd prime suffices. The separation lemma removes these positions from every possible relation. Whenever at least one block was separated in the original field the moment assertion follows already.

**Seven small positions.** The five blocks set aside have positions $j/24$ with $j=2,3,4,6,8,9,10$. Their $A_j^2$ in that order are
$$
 C=(2+\sqrt3,2+\sqrt2,3,2,1,2-\sqrt2,2-\sqrt3).
$$
An equality of magnitudes would force $\prod u_i^{e_i}=1$ for a nonzero vector $e_i\in\{0,\pm1\}$ with $u_i=c_i^2$. Their traces $u_i+1/u_i$ are $a_i=2+z C_i$, $z=x^2$. Here the indices label entries of this list. The following finite calculation is included in **small.gp**.

Take each nonempty subset. Start with $F(X)=X-a_i$ at the first entry. For each intervening entry replace $F$ by
$$
 \operatorname{Res}_Y(F(Y),\,X^2-a_i YX+Y^2+a_i^2-4).
$$
Indeed if $Y=t+1/t$ the two new roots are the traces of $tu_i$ and $t/u_i$. Evaluate the final polynomial at the last trace, or at 2 for a singleton. Take the gcd over $\mathbb Q[z]$ of its four components in the basis of powers of $\sqrt2+\sqrt3$. The maximum gcd degrees by subset size are $1,1,3,6,15,30,70$. Among all 127 subsets the only positive rational roots are $1/2$ for entries $(2,5,6)$ and $5$ for $(1,5,7)$. Neither is a rational square. This calculation works also when only some of the blocks occur.

When all blocks are small, $n$ is $3,4,6,8$ or 12. With one or two positions, distinct positive $w_j$ suffice. For 8 and 12 test the signed sums on entries $(2,4,6)$ and $(1,3,4,5,7)$ respectively. Multiply each $w_i^2$ by the common product of $4+zC_j$ over the entries to obtain $b_i$. Use the same procedure starting at $X-b_i$, joining by $(X-Y-b_i)^2-4Yb_i$ for squared sums and evaluating at the last $b_i$. The gcd degrees are 6 and 40, with only zero as a rational root. Thus (1) is nonzero.

**The exception at weight four.** When $18\mid n$, block 9 already supplies the moment criterion. At $P=1,H=2$ the products at 3, 6 and 12 are $5,13,33$ so we may remove those blocks using $5,13,11$. For 8, 4 and 18 the six positions have numerators $9,18,27,4,20,28$ over 72. Reduce at $p=1000081\equiv1\bmod72$ and choose a primitive 72nd root $\xi$ in $\mathbb F_p$. For each numerator $j$ choose either root in $\mathbb F_{p^2}$ with trace $2+16(2+\xi^j+\xi^{-j})$ and product one. All 64 subset products are distinct by **small.gp**. Inverting any chosen roots preserves distinctness by translating the set of products by a common multiplier. A true relation would reduce to a collision since the $u_i$ are algebraic units and the chosen map on roots of unity extends to a residue map. This disposes of the exceptional block.

**The exception at weight one.** Suppose $7\mid n$. Theorem 1 handles all moments. Blocks 3, 8 and 12 when present separate by primes 5, 17 and 11. In blocks 4 and 6 the values of $c^2$ are $2+\sqrt3$ and $(5+\sqrt{21})/2$. For the three sevenths all $c$ lie in the real cubic field of seventh roots of unity. To see this, the identity $c_1=c_2c_3$ at denominator 7 [3] precludes a sign change on any one radical alone. More precisely any sign change under an automorphism over the cubic field must involve all three or none, since a proper nonempty subset of the three signed logarithms cannot sum to zero. The product of the radicands is $169$, so changing all three signs is impossible. This proves the field assertion.

The real cubic field has trivial intersection with $\mathbb Q(\sqrt3,\sqrt{21})$ by degree. Conjugating either quadratic independently takes its value to its reciprocal and excludes it from a relation. Among the eight choices at sevenths there are exactly seven magnitudes since a collision requires changing all three signs and the largest logarithm must be the sum of the others. Changing three choices reverses the sign. Only for even $n$ is the extra overall sign available to compensate. This proves the claimed factor and completes the argument.

**Why rational?** At width 11 and $x=\sqrt5$, entries $(1,5,7)$ above really do collide. The trace test for three entries gives $a_1^2+a_5^2+a_7^2-a_1a_5a_7=4$, so the largest logarithm is the sum of the other two. Both overall signs are available. Thus extra algebraic weights matter even for a fairly narrow rectangle.

# 5. What the result means physically

In the close-packed classical dimer model, let the energy difference per vertical domino be $\Delta E$ with the horizontal orientation as reference. Then $x=\exp(-\Delta E/(k_B T))$. A constant common edge energy cancels in probabilities because every tiling has the same number of dominoes. In this ideal model the orientational contribution to heat capacity is $(\Delta E)^2\operatorname{Var}(V)/(k_B T^2)$ if the energies are temperature independent. At $\Delta E=0$ the orientation fluctuations remain measurable mathematically even though this heat-capacity contribution vanishes.

**A direct finite-board calculation.** On any tileable rectangle define $a_i=\cos(\pi i/(k+1))$, $b_j=\cos(\pi j/(l+1))$ with $1\le i\le\lfloor k/2\rfloor$, $1\le j\le\lfloor l/2\rfloor$. Put $d=k/2$ for odd $l$ and zero otherwise. The same classical rectangle product gives
$$
 \mathbb E_x[t^V]=\frac{Z_l(xt)}{Z_l(x)}
   =t^d\prod_{i,j}(1-p_{ij}+p_{ij}t^2),\qquad
 p_{ij}=\frac{x^2 a_i^2}{x^2 a_i^2+b_j^2}.
$$
Indeed each paired factor is proportional to $x^2a_i^2+b_j^2$ and the unpaired factors supply $x^d$. Thus $V$ has the distribution of $d$ plus twice a sum of independent Bernoulli variables. These variables describe modes. Occupancies of neighboring edges in a tiling are constrained. The formula gives an independent exact way to check the mean $d+2\sum p_{ij}$ and variance $4\sum p_{ij}(1-p_{ij})$.

For example, on the $2$ by $2$ square $Z=1+x^2$. At equal weights, the two possible values of $V$ are 0 and 2 with equal probability. Its mean and variance both equal one. At weight 2 they are $8/5$ and $16/25$.

At fixed width the log partition function per site tends, along tileable lengths, to $k^{-1}\sum_j\log c_j$. This follows from the unique largest magnitude up to the odd-width parity sign, with exponentially small relative corrections locally uniformly in $x>0$ at fixed width. Derivatives of fixed order are valid by the same finite product. The limiting mean and variance per site are therefore
$$
 \frac1k\sum_j w_j,\qquad \frac1k\sum_j w_j(1-w_j^2).
$$
Taking $k\to\infty$ next, a Riemann sum and $t=\sin\theta$ give the familiar bulk quantities
$$
 \lim\frac{\mathbb E[V]}{kl}=\frac{\arctan x}{\pi},
 \qquad
 \lim\frac{\operatorname{Var}(V)}{kl}=\frac{x}{\pi(1+x^2)} .
$$
The first limit integrates $x\cos\theta/\sqrt{1+x^2\cos^2\theta}$ over $[0,\pi/2]$ with measure $d\theta/\pi$. The second follows by differentiating with respect to $\log x$. To obtain the expected fraction of dominoes oriented vertically, double the first quantity.

Both limits are smooth through $x=1$. A drop in minimum recurrence order records coincident exponential contributions at finite width. It is not a thermodynamic phase transition. Nor do these results address interacting dimers, vacancies or laboratory data. They give exact benchmarks for finite-strip calculations and for transfer-matrix or sampling methods.

# 6. Which field produces the strongest response?

Consider a free strip with length taken to infinity first. The field is $h=\log x$. The response per column is the derivative of the expected number of vertical dominoes per column with respect to $h$, equivalently
$$
 S_k(h)=\lim_{l\to\infty}\operatorname{Var}_{e^h}(V)/l
   =\sum_{j=1}^{\lfloor k/2\rfloor} f_h(\pi j/n),\qquad
 f_h(\theta)=\frac{e^h\cos\theta}{(1+e^{2h}\cos^2\theta)^{3/2}} .
$$
Use tileable lengths throughout. Dividing by $k$ gives the same maximizer. This is an orientation susceptibility. Maximizing the heat capacity as temperature varies would involve an additional factor.

**Proposed consequence.** For all sufficiently large $k$ there is a unique global maximizer. With $n=k+1$ its field satisfies
$$
 h_k=\frac{\pi}{4\sqrt2\,n}+
 \frac{\pi^2}{n^2}\left(\frac5{64}-B_2(\delta)\right)+O(n^{-3}),\qquad
 \delta=\begin{cases}1&k\ {\rm odd},\\1/2&k\ {\rm even},\end{cases}
$$
where $B_2(t)=t^2-t+1/6$. Thus a slight preference for the orientation across the strip maximizes the response. The first parity correction is negative for odd widths and positive for even widths. An exact arithmetic change at $h=0$ need not locate this maximum.

**Derivation.** Uniformly in $h$, the quadrature error in replacing the sum by $n$ times the bulk integral is bounded by an absolute constant. Indeed $y/(1+y^2)^{3/2}$ for $y\ge0$ is bounded and unimodal, so the total variation in $\theta$ is uniformly bounded. The bulk integral is $g(h)=1/(2\pi\cosh h)$. Hence every global maximizer tends to zero. A maximizer exists since the sum is positive and tends to zero at either end of the real line.

On a compact neighborhood of zero, Euler–Maclaurin gives
$$
 S_k(h)=ng(h)-\tfrac12 f_h(0)-\frac{\pi}{2n}B_2(\delta)e^h+O(n^{-3}).
$$
Indeed the left endpoint is omitted, the last grid point lies $\delta$ steps from $\pi/2$, and the endpoint derivatives in $\theta$ are $0,-e^h$. The right endpoint value is zero and the third Bernoulli polynomial vanishes at both offsets. The expansion holds also after one or two $h$ derivatives by applying the same formula to the derivatives of $f$. Since $g''(0)=-1/(2\pi)$ the maximum is unique for sufficiently large $k$. Setting the first derivative to zero gives $h_k=O(1/n)$. Now $g'''(0)=0$ and the first two field derivatives of $f_h(0)$ at zero are $-1/(4\sqrt2)$ and $-5/(8\sqrt2)$. Substitution gives the stated expansion.

For example the numerical stationary weights at widths 12 and 13 are approximately 1.05522 and 1.03465. The file **peak.py** tests the second coefficient by subtracting the predicted leading term. This is an application of classical finite-size analysis [8,9]. It does not rely on the proposed Lucas classifications, and no novelty claim is made for the expansion.

# Sources and scope

1. P. W. Kasteleyn, *The statistics of dimers on a lattice I*, Physica **27** (1961), 1209–1225. H. N. V. Temperley and M. E. Fisher, *Dimer problem in statistical mechanics — an exact result*, Philos. Mag. **6** (1961), 1061–1063.
2. R. P. Stanley, *On dimer coverings of rectangles of fixed width*, Discrete Appl. Math. **12** (1985), [DOI](https://doi.org/10.1016/0166-218X%2885%2990042-3).
3. X. Guo and Z. Tao, [arXiv:2605.28195v1](https://arxiv.org/abs/2605.28195v1), Theorem 4 and Remark 5.
4. W. Ljunggren, *Zur Theorie der Gleichung $x^2+1=Dy^4$*, Avh. Norske Vid. Akad. Oslo (1942), no. 5, 1–27. See also [arXiv:1306.0883](https://arxiv.org/abs/1306.0883), the example on Ljunggren's equation.
5. I. Doxsee, *Odd multiplicity in nine families of Lucas cyclotomic factors* and *Odd multiplicity after doubling the index*, [working drafts](https://github.com/iandoxsee/polygon-tilings/tree/main/working-notes/nine).
6. I. Doxsee, *Primitive divisors of odd multiplicity at Lucas indices of totient eight and their multiples* and addendum, [working drafts](https://github.com/iandoxsee/polygon-tilings/tree/main/working-notes/quartic).
7. I. Doxsee, *Primitive divisors and conjugate square classes at Lucas indices 21 and 42*, §§1–5, [working draft](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/quartic/paired.pdf).
8. Izmailian, Oganesyan and Hu, *Exact finite-size corrections of the free energy for the square lattice dimer model under different boundary conditions*, [Phys. Rev. E 67, 066114](https://doi.org/10.1103/PhysRevE.67.066114).
9. Izmailian, Papoyan and Ziff, *Exact finite-size corrections in the dimer model on a planar square lattice*, [J. Phys. A](https://doi.org/10.1088/1751-8121/ab2fed).

The proposed contributions are the noncancellation argument and the resulting exact recurrences, together with the rational specialization using the companion proofs. The thermodynamic identities are included for interpretation. No claim of priority or formal verification is made. Ian Doxsee used Astra 6.3 extensively in this project. ChatGPT and Codex assisted with these extensions, mathematical arguments, computations and writing.
