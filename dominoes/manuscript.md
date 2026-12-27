# Multiplicative relations and minimum recurrences for domino tilings of rectangles and cylinders

**Working manuscript for independent review.** Computer-assisted proof proposal, developed with extensive use of Astra for the mathematics, programming and exposition. The finite reduction still uses linked technical appendices. This version has not been refereed.

## Abstract

Let $D_k(l)$ count domino tilings of a $k$ by $l$ rectangle. We propose a basis of at most three elements for the integer multiplicative relations among the positive factors of the rectangle product. Its restriction to differences of subsets gives the four primitive identities conjectured by Guo and Tao. We obtain the minimum recurrence order of $D_k(l)^t$ in the length for every positive integer $t$. For $t=1$ the order is Stanley's degree multiplied by $7/8$ when $14\mid k+1$ and by $3/4$ when $30\mid k+1$, with both factors applied when appropriate. For $t>1$ a further parity effect occurs already at width six. The proof reduces all denominators to divisors of one modulus, verifies a cyclotomic norm condition on that finite set, and resolves the remaining factors by conjugation.

For single tilings of the cylinder $C_m\times P_{2l}$ with odd $m$, the same argument gives a reduction by a factor of $15/16$ precisely when $15\mid m$. This includes Perepechko's previously reported order 120 at circumference 15.

## 1. The problem and the main statements

Stanley gave an explicit denominator for the generating function of $D_k(l)$ and conjectured that its roots were simple. Guo and Tao disproved this and asked for a classification of coincidences [GT, Theorem 4, Question 8 and Conjectures 9–10]. In their first example, $k=13$, the original denominator has degree 128 and the reduced denominator has degree 112 [GT, Remark 5]. Throughout we include **all** rectangle lengths starting at zero, with $D_k(0)=1$.

Write $n=k+1$, $h=\lfloor k/2\rfloor$ and

$$
I_n=\{j/n:1\le j<n/2\},\qquad
c(u)=\cos(\pi u)+\sqrt{1+\cos^2(\pi u)}.
$$

**Theorem A (proposed).** The kernel of $e\mapsto\prod_{u\in I_n}c(u)^{e_u}$ on $\mathbb Z^{I_n}$ has as a basis the exponent differences of the following identities whenever their arguments belong to $I_n$.

$$
\begin{aligned}
c(1/7)&=c(2/7)c(3/7),\\
c(1/30)&=c(11/30)c(1/3),\\
c(7/30)&=c(13/30)c(1/3).
\end{aligned}
$$

The rank is therefore $[7\mid n]+2[30\mid n]$, where brackets denote indicators. The factors and identities are those of Guo and Tao. The assertion concerns **all integer exponents**, even when one factor occurs many times.

**Theorem B (proposed).** For $t\ge1$ an integer, let $s=t+1$. The minimum homogeneous constant-coefficient recurrence order of $D_k(l)^t$ in $l$ is obtained as follows.

* Start with $2^{[2\mid n]}s^h$.
* If $7\mid n$, replace one factor $s^3$ by $s^3-t^3$ for even $n$ or by $s^3-(t-1)^3$ for odd $n$.
* If $30\mid n$, replace one factor $s^5$ by $(2t+1)(4t^2+3t+1)$.

**Theorem C (proposed).** For odd $m\ge3$, let $Z_m(l)$ count perfect matchings of $C_m\times P_{2l}$, with $Z_m(0)=1$. The order of $Z_m(l)^t$ in $l$ is $s^{(m-1)/2}$, with one factor $s^4$ replaced by $s^4-t^4$ if $15\mid m$.

These are pointwise powers, counting ordered lists of tilings with repetitions allowed. Our proofs of B and C use A. The finite computations concern A alone.

## 2. The part requiring finite verification

We specify the exact input from the [technical proof and programs](all-widths.md). It suffices to prove that **any integer relation is supported on reduced denominators in**

$$
\{3,4,5,6,7,8,10,12,30\}.
$$

We explain why no restriction on the size of the exponents enters this part. The earlier subset proof also exploited the fact that two unequal factors cannot cancel with unit exponents. We postpone that step and treat it differently.

### 2.1. A partner for each index

Let $N$ be the least common multiple of the reduced denominators with nonzero exponent. Reindex the same fractions with denominator $N$. Put $\zeta_b=\exp(2\pi i/b)$, $K=\mathbb Q(\zeta_{2N})$, and

$$
A_j=2\cos(\pi j/N),\qquad d_j=4+A_j^2=6+\zeta_N^j+\zeta_N^{-j}.
$$

Over $K$ adjoin the square roots of the $d_j$. Each automorphism acts on $\sqrt{d_j}$ through a sign character $\chi_j$. It sends $c(j/N)$ to itself or to its negative reciprocal. Apply the automorphism to a relation, take the logarithm of the absolute value, multiply by $\chi_i$ and average. By character orthogonality the remaining terms are exactly

$$
\sum_{j:\,d_i/d_j\in K^{\times 2}} e_{j/N}\log c(j/N)=0.
$$

The character criterion follows by testing whether $\sqrt{d_i}/\sqrt{d_j}$ is fixed. This includes the trivial character. In particular each supported $i$ must have a distinct supported partner $j$ with $Y^2=d_i d_j$ in $K$. Here we used only that each logarithm is strictly positive and $e_{i/N}\ne0$. A prior public argument for this separation and the use of the support denominator appears in [the October discussion](priority.md).

### 2.2. One modulus

We use the following computer-assisted lemma. If for every prime $p\mid N$ some $i$ prime to $p$ has a distinct partner as above, then $N$ divides

$$
B=2^{15}3^6 5^4 7^3 11^3 13^3 17^3 19^2 23^2 29^2
\cdot31\cdot37\cdot41\cdot43\cdot47\cdot53.
$$

Indeed, the [integral lift](lift.md) uses the partner property to obtain $Y\equiv A_iA_j\pmod 2$ and bounds the number of nonzero coefficients by averaging squared absolute values. A small determinant preserves equalities of pairwise sums of exponents when lifting to Laurent polynomials. The lift would force the two factors in the square to have the same nonzero roots, contradicting $d_i\ne d_j$. The [path argument](lift317.md) gives the exponent limits at primes through 29. The [large-prime enumeration](lift97.md) excludes primes above 97. Finally the [coefficient tests](lift53.md) exclude first powers from 59 through 97 and all higher powers from 31 through 97. Each appendix after the partner step takes only $N,i,j,Y$ as input. In particular none assumes a bound on the coefficients of the original multiplicative relation.

Every prime dividing the actual $N$ occurs to its full exponent in at least one reduced denominator. Thus the index needed for that prime exists by Section 2.1. This gives a single modulus for all prime sets. Earlier work in [S1478](priority.md) treats arbitrary integer exponents for a fixed finite set of primes with a modulus depending on that set.

### 2.3. Finite norm and orbit tests

For $m>2$ let $F_m=\mathbb Q(\zeta_m+\zeta_m^{-1})$. Pairing inverse roots in the cyclotomic product for $\alpha=1+\sqrt2$, $\beta=1-\sqrt2$ gives

$$
L_m=N_{F_m/\mathbb Q}(6+\zeta_m+\zeta_m^{-1})
=\prod_{v\mid m}P(v)^{\mu(m/v)},\qquad
P(v)=\frac{\alpha^v-\beta^v}{\alpha-\beta}.
$$

The [divisor computation](all-widths.md#3-certify-the-finite-list) certifies that some odd prime outside $m$ occurs to odd valuation in $L_m$ for every divisor of $B$ except $1,2,7,30$. It uses negative quadratic characters without factoring $L_m$. There are 247,726,076 such tests and 6,093 additional multiplier tests. The [local argument](support.md#4-certifying-all-exponents-at-once) explains why the multipliers suffice. No assertion about all Sylvester–Pell factors is required.

Here is why an odd valuation can be used even when its prime ramifies in $K$. If $a\in F\subseteq K$ is nonzero with a square root in $K$, then $\sigma(\sqrt a)/\sqrt a\in F$ for every $\sigma$ in the abelian Galois group of $K/\mathbb Q$. Each automorphism fixing $F$ acts by the same sign on both numerator and denominator. Thus the parities of valuations of $a$ in $F$ are constant on conjugate primes.

For an order $m$ passing the test and $[F_m:\mathbb Q]\ge3$, a prime ideal of odd valuation on one conjugate of $d_j$ divides no other conjugate. Indeed reduction preserves the order of the roots of unity and $u+u^{-1}=v+v^{-1}$ gives $u=v^{\pm1}$. The quotient of two different conjugates has odd valuation there and valuation zero at a prime for a third conjugate. Therefore their square classes in $K$ differ. Their class stabilizers fix exactly $F_m$. The [comparison between orders](support.md#2-a-test-local-to-each-reduced-denominator) then gives disjoint orbits. Equal real fields for distinct such orders could only arise for $m$ and $2m$ with $m$ odd, and the same reduction distinguishes the orders in that case.

The remaining small orders $3,4,5,6,8,10,12$ have orbits of size at most two. Orders 7 and 30 have orbits of size one by the three displayed identities. In a three-term identity Section 2.1 would give a singleton term unless all three classes agree. This proves the support claim.

## 3. Integer relations at the exceptional orders

### 3.1. Checking the generators

Here are direct verifications of the identities in Theorem A. Write $X,Y,Z$ for twice the cosines at the three sevenths, in numerator order. Then $X^3-X^2-2X+1=0$, $Y=X^2-2$, $Z=X^2-X-1$. Substitution gives

$$
X^2-Y^2-Z^2=2X^2-5>0,\qquad
(2X^2-5)^2=(4+X^2)Y^2Z^2.
$$

The inequality uses $X>\sqrt3$. Thus $X^2-Y^2-Z^2=YZ\sqrt{4+X^2}$. For a positive variable in place of $X$ the difference between the sides is strictly increasing since $YZ<4$. The quantity $2\sinh(\operatorname{arsinh}(Y/2)+\operatorname{arsinh}(Z/2))$ solves the equation by addition of hyperbolic functions. This proves the first identity.

For $(a,b)=(1,11),(7,13)$ put $A_j=2\cos(j\pi/30)$ locally. Product-to-sum gives

$$
A_a^2+A_b^2-\sqrt5 A_aA_b=1,\qquad
\sqrt{4+A_b^2}=2A_a-\sqrt5 A_b.
$$

The second expression is positive since $A_a>\sqrt2$ and $0<A_b<1$. Hence $A_a$ is twice the hyperbolic sine of $\log c(b/30)+\log c(1/3)$, proving the other two identities.

### 3.2. Removing the two-element orbits

At each of $5,8,10,12$ only two factors occur. The [exceptional-order valuation argument](orders.md#2-the-exceptional-orders) separates these orders from one another and from the remaining orders, using respectively $29,17,41,11$. So we can work with each pair alone. A Galois automorphism exchanging its two underlying cosine squares sends their positive logarithms $U,V$, after taking absolute values of conjugate factors and then logarithms, to $\pm V,\pm U$. Indeed the factors solve $T-T^{-1}=2\cos(\pi u)$ and the conjugate cosine may change sign. An integer relation would imply both $|a|U=|b|V$ and $|a|V=|b|U$. Because $U,V$ are positive and different, both coefficients vanish.

### 3.3. Splitting the remaining fields

Eliminate $c(1/7),c(1/30),c(7/30)$ with the three identities. Square the relation. Absent factors may be included with exponent zero.

The seventh factors belong to the real cubic subfield of $\mathbb Q(\zeta_7)$. Indeed the three radicands have the same square class already over $\mathbb Q(\zeta_{14})$ by Section 2.1 applied at denominator 7 alone. Their product is $L_7=169$, so that common class is trivial. The two remaining thirtieth factors belong to $\mathbb Q(\zeta_{60})$ by Section 3.1, as does $c(1/3)=(1+\sqrt5)/2$. The other squares are

$$
c(1/4)^2=2+\sqrt3,\qquad c(1/6)^2=(5+\sqrt{21})/2.
$$

The cubic field has trivial intersection with $\mathbb Q(\zeta_{60},\sqrt7)$ by coprime degrees. Hence the seventh product in the squared relation is rational, and is one because it is a positive algebraic unit. Each $c(u)$ is a unit by its monic quadratic with constant term $-1$ over the cyclotomic integers. An automorphism raising $\zeta_{14}$ to its ninth power sends numerator 2 to 3 and 3 to 1 up to signs on logarithms of absolute values. The original pair has decreasing positive logarithms, the image has increasing magnitudes. Thus no fixed nonzero ratio of integer coefficients can give a dependence.

Next flip $\sqrt7$ while fixing $\mathbb Q(\zeta_{60})$, possible since 7 is unramified in that field. This inverts the square at $1/6$ and forces its exponent to vanish. Now raise $\zeta_{60}$ to its 31st power. This inverts $2+\sqrt3$ and fixes $\sqrt5$. It negates the odd-index $A_j$ and thus negates the two remaining thirtieth factors by Section 3.1. Their squares stay fixed. The exponent at $1/4$ vanishes as well.

### 3.4. A quarter turn on logarithms

Set $x=\log c(11/30)$, $y=\log c(13/30)$, $z=\log c(1/3)$. The automorphism $T$ raising $\zeta_{60}$ to its seventh power acts on logarithms by taking log absolute values after conjugation. This is well defined on the rational span of these logarithms. After clearing denominators, any equality of absolute products gives a quotient equal to $\pm1$ since the elements are real, so every conjugate preserves the equality of absolute values.

We have $Tz=-z$, $Tx=\pm y$ and $Ty=\pm(x+z)$ by the images of the cosines. Also $|T(x+z)|=y+z$ and $|T(y+z)|=x$ by the other two thirtieth factors. Positivity forces $Tx=-y$ and $Ty=x+z$. Therefore

$$
T(x+z/2)=-(y+z/2),\qquad T(y+z/2)=x+z/2.
$$

The two shifted vectors are nonzero and rationally independent since a rational eigenvalue with square $-1$ is impossible. Their span is negated by $T^2$, which fixes $z$. This proves independence of $x,y,z$. The original substitutions were integral and each generator has its own eliminated coordinate with coefficient one. Theorem A follows.

### 3.5. Return to subsets

Disjoint subsets correspond to exponents in $\{-1,0,1\}$. At thirtieths the exponents in numerator order $1,7,11,13,10$ are $(a,b,-a,-b,-a-b)$. Up to reversal, the nonzero choices for $(a,b)$ are $(1,0),(0,1),(1,-1)$. The third gives

$$
c(1/30)c(13/30)=c(7/30)c(11/30).
$$

No such relation contains another proper one. The seventh relation contributes a fourth primitive identity. Any combination using both disjoint groups of indices decomposes. This is the classification in [GT, Conjecture 9].

## 4. Counting ordered tuples on rectangles

For a parameter $w>0$ write $r=(w+\sqrt{w^2+4})/2$. The polynomials $p_0=1$, $p_1=w$, $p_{b+2}=wp_{b+1}+p_b$ satisfy

$$
p_l(w)=\frac{r}{r+r^{-1}}r^l+
        \frac{r^{-1}}{r+r^{-1}}(-1/r)^l.
$$

The [classical rectangle formula](stanley.md) gives $D_k(l)=\prod_{u\in I_n}p_l(2\cos\pi u)$ with a further factor $(1+(-1)^l)/2$ if $k$ is odd. In particular every exponential term has positive weight. The same holds after raising the sequence pointwise to a positive integer power. The minimum order is the number of distinct bases, because each contributes a distinct simple pole after equal bases are combined. This also gives the rational recurrence order, since the sequence is rational and matrix ranks over $\mathbb Q$ agree with those over $\mathbb C$.

In $t$ copies each index supplies a count $a$ of positive choices between zero and $t$. Its resulting base is $(-1)^{t-a}c(u)^{2a-t}$. If $n$ is even there is an independent overall sign, counted once, as the parity factor is idempotent. Two absolute products agree precisely when the difference of their count vectors is a relation from Theorem A.

At sevenths, points of $[0,t]^3$ with integer coordinates on each line of step $(1,-1,-1)$ are consecutive. If the overall sign is available, count the first point on each line. Precisely $t^3$ points have a predecessor. Without that sign, one step reverses sign and two steps preserve it. Count the first point for each parity, excluding the $(t-1)^3$ points with a predecessor two steps back.

At thirtieths, including thirds, record $(a+c,b+d,a+b+e)$ from five counts in the numerator order above. For $i=a+c$, the possible $a$ form an integer interval of width $w_i=\min(i,2t-i)$. The analogous statement holds for $j=b+d$. Thus there are $w_i+w_j+t+1$ possible third coordinates. Summing and using $\sum_{i=0}^{2t}w_i=t^2$ gives

$$
(t+1)(2t+1)^2+2(2t+1)t^2=(2t+1)(4t^2+3t+1).
$$

The remaining counts are independent. This proves Theorem B. At $t=1$ we obtain

$$
2^{\lceil k/2\rceil}(7/8)^{[14\mid n]}(3/4)^{[30\mid n]}.
$$

Thus the proposed answer to [GT, Conjecture 10] is affirmative. Exactly 189 of every 210 widths have simple roots. At $t=2$, width six already has a reduction. There are 26 distinct bases instead of 27 because two steps along the seventh relation become possible.

## 5. Odd cylinders

Embed the graph as $2l$ concentric $m$-cycles. Orient the innermost cycle clockwise, alternate the direction on successive cycles, and direct all radial edges outward. Each quadrilateral has an odd number of clockwise edges, as does the bounded central face since $m$ is odd. By the planar Kasteleyn orientation theorem the count is the absolute Pfaffian of the skew adjacency matrix. The empty case is immediate, so suppose $l>0$.

Let $J$ be the consistently oriented skew adjacency of the $m$-cycle, $H$ that of the forward path on $2l$ vertices and $E=\operatorname{diag}(1,-1,\ldots,1,-1)$. In a suitable vertex order the matrix is

$$
J\otimes E+I\otimes H.
$$

Diagonalize the cycle by Fourier modes. Its eigenvalues are $i w_j$ with $w_j=2\sin(2\pi j/m)$, up to the common orientation convention. The path block is $H+i w_j E$. Its leading minors satisfy $b_0=1$, $b_1=i w_j$ and

$$
b_a=(-1)^{a-1}i w_j b_{a-1}+b_{a-2}.
$$

Consequently $b_a=p_a(w_j)$ for even $a$ and $b_a=i p_a(w_j)$ for odd $a$. The zero mode contributes one. Opposite modes have the same positive determinant, so taking the square root yields

$$
Z_m(l)=\prod_{j=1}^{(m-1)/2}p_{2l}(w_j)
=\prod_{\substack{1\le a<m\\ a\ {\rm odd}}}p_{2l}(2\cos(\pi a/(2m))).
$$

Indeed the integers $a=|m-4j|$ are distinct odd integers in the stated range. Splitting even and odd indices in the rectangle formula also gives $Z_m(l)D_{m-1}(2l)=D_{2m-1}(2l)$.

As a function of $l$, every mode now has two positive bases $c^2,c^{-2}$ with positive weights. Theorem A restricts to this subset of $I_{2m}$. Every reduced denominator here is even, excluding sevenths and thirds. The four odd thirtieth numerators are available exactly when $15\mid m$, since then $m/15$ is odd. Setting the exponent of $1/3$ to zero leaves the single relation with step $(1,-1,-1,1)$ on those four coordinates. In the integer box $[0,t]^4$ exactly $t^4$ points have a predecessor. The same counting argument proves C. If all lengths are included, inserting zero at odd lengths doubles the order by replacing each positive base by its two signed square roots.

For $m=15$ and $t=1$ the order is $2^3(16-1)=120$, as reported by Perepechko [OEIS A028486]. At $m=45$ this predicts $15\cdot 2^{18}=3{,}932{,}160$ for even lengths. No assertion about even circumferences is made here.

## 6. Reproduction and limits

Use the [finite proof check list](all-widths.md#reproduce-the-computation). The bounded exponent test in `orders.js` gives an independent check on the last step for subsets. Section 3 replaces that step for arbitrary powers. The [audit](audit.md) records tests and corrections. No formal proof or external review is claimed.

Run the following additional command from the repository root with Node.js 18 or newer.

```sh
node dominoes/moments.js
```

The [program](moments.js) builds the board counts directly by recording occupied cells on the frontier between successive columns. For cylinders it considers every edge of the cycle in turn and then complements the occupied set. Its rank calculation uses the Hankel matrix $(a_{i+j})_{0\le i,j<d}$ modulo the prime 1,000,003. A nonzero minor proves a lower bound in characteristic zero. The known identities give the matching upper bounds in these examples without relying on the full exclusion argument.

| Board | Power | Observed rank |
|---|---:|---:|
| Width 6 | 1, 2, 3, 4, 5 | 8, 26, 56, 98, 152 |
| Width 13 | 1, 2 | 112, 1,026 |
| Cylinder circumference 3, 5, 7, 9, 11, 13, 15 | 1 | 2, 4, 8, 16, 32, 64, 120 |

The thirtieth block is also checked by direct enumeration of five counts for $1\le t\le12$. These examples test the formulas, and do not establish them in general. A general proof for Sylvester–Pell squares or irreducibility of Stanley's polynomial is outside this argument.

## References and provenance

* [GT] X. Guo and Z. Tao, [Counterexamples to Stanley's conjecture on dimer coverings](https://arxiv.org/abs/2605.28195v1), arXiv:2605.28195v1, 2026. In particular Theorem 4, Remark 5 and Conjectures 9 and 10.
* R. P. Stanley, [On dimer coverings of rectangles of fixed width](https://doi.org/10.1016/0166-218X%2885%2990042-3), Discrete Applied Mathematics 12 (1985), 81–87.
* P. W. Kasteleyn, The statistics of dimers on a lattice I, Physica 27 (1961), 1209–1225. H. N. V. Temperley and M. E. Fisher, Dimer problem in statistical mechanics — an exact result, Philosophical Magazine 6 (1961), 1061–1063. For the planar orientation theorem see also P. W. Kasteleyn, Graph theory and crystal physics, in Graph Theory and Theoretical Physics (1967).
* S. Perepechko, [comment on OEIS A028486](https://oeis.org/A028486), 28 April 2015. The entry cites A. M. Karavaev and S. N. Perepechko, [Dimer problem on cylinders: recurrences and generating functions](https://www.mathnet.ru/eng/mm3533), 2014. We have not inspected that paper.
* [October 2026 discussion of square classes](https://github.com/the-omega-institute/trureturing/issues/22892#issuecomment-6456230338) and [December 2026 fixed-support draft S1478](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/algebra-and-coding/s1478-stanley-dimer-prime-support/PROOF.md). These are online research notes. See the [literature comparison](priority.md) for limitations and related calculations.

Before submission, integrate the technical appendices, obtain an outside mathematical and computational review, inspect the primary literature on cylinders, and check current versions of related work. No claim of priority is made here.
