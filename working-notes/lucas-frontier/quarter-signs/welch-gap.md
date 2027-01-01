# A short square product gives a smaller height bound

[Sign correlation in Lean](WelchGap.lean) · [Integer checks](audit-welch-gap.py) · [Arithmetic input](individual-collapse.md#2-arithmetic-input)

**Paper argument.** A failure in the setting of [the product test](individual-collapse.md) forces every pair of conjugate factors to have a square product when $PQ$ is even. We use at most **four factors**, regardless of the field degree. A correlation inequality finds a square root with the correct sign at a strict majority of real embeddings. A Padé approximation turns that majority into a height bound.

## 1. Consequences for Lucas sequences

Take $n=p,2p$ for prime $p\ge17$, $d=(p-1)/2$, and assume full real signature rank as in the [arithmetic input](individual-collapse.md#2-arithmetic-input). For admissible $P,Q$ with $Q\not\equiv2\bmod4$, failure implies
$$
 \log |P|\ll d+\sqrt d\log(2|Q|).
$$
All implied constants can be replaced by the integers below. **Neither statement needs a no-correction hypothesis.** This includes the corrected even-$P$ case left out by the earlier height argument.

Using the same certified auxiliary prime lists as in [the original table](individual-collapse.md#1-two-concrete-conclusions), every admissible $P$ has a witness at both $p$ and $2p$ throughout the following $Q$ ranges, subject only to $Q\not\equiv2\bmod4$.

| $p$ | $d$ | majority $a$ | approximation degree $H$ | $E$ | $\lvert Q\rvert$ at most |
|---:|---:|---:|---:|---:|---:|
| 73 | 36 | 21 | 26 | 6088 | $2^{672}$ |
| 89 | 44 | 26 | 24 | 5214 | $2^{621}$ |
| 127 | 63 | 36 | 20 | 3568 | $2^{290}$ |
| 257 | 128 | 70 | 13 | 1706 | $2^{31}$ |

The general bound applies to growing $p$ subject to the same field hypothesis. The table is an illustration using the previously verified prime lists.

## 2. Finding the signs

Write $K=\mathbb Q(\zeta_p)^+$ and $B_i=P^2-c_iQ$, where $c_i=2\pm(\zeta_p^i+\zeta_p^{-i})$ with the common sign chosen for the index. The $c_i$ are distinct algebraic integers, in $(0,4)$ at every embedding. Suppose $P^2\ge8|Q|$. All $B_i$ are totally positive. Odd $P,Q$ are already excluded by (1) of the [arithmetic input](individual-collapse.md#2-arithmetic-input), since the twist has both signs. In the other cases every product $B_iB_j$ is a square in $K$, including a possible correction because the ratios of the uniformizers are squares.

Let $m=\binom d2$. For each of the $m$ pairs choose an integral square root, and form its sign vector in $\{\pm1\}^d$ over the embeddings. Let $a$ be the least integer $\ge d/2$ such that
$$
              (2a-d)^2(m-1)\ge d(m-d).
$$
Two vectors associated to distinct pairs, allowing equal values, agree on at least $a$ coordinates after possibly reversing one sign. Indeed for their $m\times d$ sign matrix $V$, the sum of squared entries in $VV^t$ equals that in $V^tV$, at least $dm^2$ from its diagonal. The $m$ diagonal entries in $VV^t$ contribute $md^2$, giving a squared off-diagonal entry at least $d(m-d)/(m-1)$. This is the Welch bound. [signCorrelation](WelchGap.lean) proves the inequality with a strict integer threshold.

Multiply the selected roots and divide out any shared $B_i$, which is totally positive. Thus for a set $I$ of two or four indices, $\prod_{i\in I}B_i$ has a square root $y$ positive at $a$ or more embeddings. It is integral by its square. Put $2k=|I|$ and
$$
 F(T)=\prod_{i\in I}(1-4c_iT),\qquad x=Q/(4P^2).
$$
At each embedding, $y/P^{2k}$ equals one of the two values $\pm\sqrt{F(x)}$. On the selected majority the sign is positive.

## 3. An integral approximation with explicit constants

Choose an integer $H\ge2$, set $J=2H-1$, and put
$$
 D=(H-2)!\,4^{H-2}16^{(H-2)(H+1)}.
$$
Write $S(T)=\sqrt{F(T)}$ with constant coefficient one. Its coefficients are algebraic integers by the binomial series since $4^j\binom{1/2}{j}$ is integral. At every embedding, the coefficient of degree $j$ has absolute value at most $4\cdot16^j$ by the Cauchy estimate on the circle of radius $1/16$.

Find polynomials $U,V$ over the integers of $K$, with degrees at most $H,H-2$ respectively, $V\ne0$, such that
$$
                      U-VS=O(T^J).
$$
To do so force the coefficients of $VS$ at degrees $H+1,\ldots,2H-2$ to vanish, then take $U$ to be its truncation through degree $H$. These are $H-2$ homogeneous equations in $H-1$ unknown coefficients of $V$. A nonzero solution is given by signed maximal minors of a full-rank subsystem. If the rank is $r$, take $r$ independent rows and $r+1$ columns including $r$ independent ones, extending the result by zeros. For rank zero use $V=1$.

Every coefficient of $V$ has absolute value at most $D$ at every embedding. In each determinant term, the sum of the coefficient indices from $S$ is the sum of the row degrees used minus the sum of the chosen column indices. This is at most
$$
 \sum_{j=H+1}^{2H-2}j - \sum_{i=0}^{H-3}i=(H-2)(H+1),
$$
since each added row exceeds every column index. The factorial and the powers of four in $D$ cover the remaining factors. Each coefficient of degree $j$ in $VS$ or $U$ is therefore bounded by $5D16^j$ by geometric summation.

**Nonvanishing.** The polynomial $R=U^2-FV^2$ is nonzero since $F$ has simple roots. At every embedding
$$
 \|R\|_1<64D^2 16^{2H}.
$$
Indeed $\|U\|_1<6D16^H$, $\|V\|_1\le D16^{H-2}$ and $\|F\|_1\le17^4$, where these norms sum absolute coefficients. If $x$ were a root, its reduced denominator, at least $P^2$ by coprimality, would divide the leading coefficient in the ring of integers. This follows by clearing denominators and using Bézout on the rational numerator and denominator. A nonzero algebraic integer has absolute value at least one at some embedding by its norm. Consequently
$$
                 P^2\ge64 D^2 16^{2H}\quad\Longrightarrow\quad R(x)\ne0.
$$

## 4. Norm inequality

Assume the preceding size condition and $P^2\ge8|Q|$. The number
$$
           Z=(4P^2)^H\left(U(x)-V(x)y/P^{2k}\right)
$$
is a nonzero algebraic integer, since $\deg V\le H-2$, $k\le2$ and $R(x)\ne0$. We have $16|x|=4|Q|/P^2\le1/2$. At all embeddings the expression in parentheses is bounded in absolute value by $20D$. At the $a$ selected embeddings the approximation instead gives a bound of $10D(16|x|)^J$ by summation of the tail. Bound both constants by 32 and take norms to get
$$
               (P^2)^{aJ-dH}\le (32D4^H)^d(4|Q|)^{aJ}.       \tag{1}
$$

For explicit use choose $H$ so $g=aJ-dH>0$. For $|Q|\le2^b$ put $u=\lceil\log_2 D\rceil$ and
$$
 E=\max\left(b+3,\ 6+2u+8H,\
 \left\lceil\frac{(2H+5+u)d+(2+b)aJ}{g}\right\rceil\right).
$$
Failure thus gives $P^2\le2^E$, including cases where the size assumptions above fail. The asymptotic form follows by choosing $H=\lceil 4\sqrt d\rceil$, since $2a-d\ge\sqrt{d/2}$ for $d\ge8$, hence $g\ge d$, and $\log D=O(H^2)$.

Finally, for $M=2^{\lceil E/2\rceil}$ the [forced prime product](individual-collapse.md#3-a-single-prime-forces-a-divisor) must be at most $2^b M(M^2+4\cdot2^b)$ by the bound on the nonzero displacement. The prime products in §1 exceed this number. The [script](audit-welch-gap.py) checks this using just their previously certified bit lengths, and verifies the inequalities on $M^2$ by direct integer powers. It also constructs the signed Hankel minors and checks the exact residual and coefficient bounds on 56 models with two or four integer slopes, including all four degrees used in the table. These models exercise the approximation independently of the field arithmetic. Run `python3 -B audit-welch-gap.py`.

## 5. A different dependence on the field degree

Here is an alternative without sign correlation. It gives
$$
 \log|P|\ll d\log d+(\log d)\log(2|Q|).
$$
It uses the same pair-square input and is useful for larger $Q$. We spell it out as an independent argument because it avoids lower bounds for linear forms in logarithms.

Choose $t$ minimal with $E_0=2^{t-1}\ge4d$. Then $t\le d$ for $d\ge8$. Select $t$ distinct $B_i$. For each even subset $I$ of these indices choose the square root $y_I$ of the product coherently by taking individual roots in an algebraic closure and multiplying. The even products are integral in $K$ by the pair hypothesis. Under the assumption $P^2\ge8|Q|$ choose an extension of each embedding to the closure. It gives one pattern of signs $\epsilon_i$ for the individual roots, hence $\epsilon_I=\prod_{i\in I}\epsilon_i$ for the even products. At most $d$ patterns occur.

Write $S_I(T)=\prod_{i\in I}\sqrt{1-4c_iT}$ with constant term one. Find polynomials $A_I$ over the integers of $K$ of degree $\le t-|I|/2$ with coefficients of house at most $d^{O(1)}$, not all zero, satisfying
$$
         \sum_I \epsilon_I A_I(T) S_I(T)=O(T^{t+1})
$$
for **each** of the observed patterns. Here house means maximum absolute value over all embeddings. There are $N_0=E_0(1+3t/4)$ unknowns and at most $R_0=d(t+1)$ linear conditions. Thus $N_0\ge3R_0$. Matrix entries are integral with house at most $2^t16^t$ by the same Cauchy estimate.

For completeness, select $d$ linearly independent integral elements of house at most two, for example $\eta_1,\ldots,\eta_d$ at prime conductor. Their independence follows since $\Phi_p$ has nonzero constant term. Let each unknown range over linear combinations with integer coordinates in $[0,W]$. All outputs have house at most $A W$, where $A=2d N_0 32^t$. Distinct outputs in one coordinate are separated by at least one in the sup norm over embeddings by the algebraic norm. Thus there are at most $(2AW+2)^{dR_0}$ outputs, fewer than $(W+1)^{dN_0}$ inputs when $W=4A$. Subtract a colliding pair.

Form the product of the displayed series over **all** $E_0$ sign patterns modulo simultaneous reversal. This is a nonzero integral polynomial of degree at most $tE_0$. Indeed the distinct linear factors $1-4c_iT$ are independent modulo squares by their simple zeros. The formal multiquadratic extension therefore has the independent radical monomials as a basis, and the product is invariant under all sign changes. Each term after multiplying out has even powers of each radical if it survives sign symmetrization. The weighted degree bound follows since each radical counts as degree $1/2$. At every embedding each coefficient of this polynomial is bounded by $\exp(O(E_0\log d))$. For example use the maximum modulus on $|T|=1/32$, where each factor is bounded by $d^{O(1)}$, then Cauchy's estimate through degree $tE_0$.

If this polynomial vanishes at $x=Q/(4P^2)$ the denominator argument bounds $\log|P|\ll d\log d$. Otherwise
$$
 (4P^2)^t\sum_I A_I(x)y_I/P^{|I|}
$$
is a nonzero algebraic integer. At every embedding the observed pattern kills all terms through degree $t$. Indeed the equations hold in $K$ for that pattern before applying the embedding. The Cauchy bounds on the series coefficients and $16|x|\le1/2$ give an absolute bound
$$
                    (4P^2)^t d^{O(1)}(16|x|)^{t+1}
$$
at each embedding. This is at least one for some embedding, giving $\log |P|\ll(\log d)\log(2|Q|)$. This proves the stated alternative.

Neither argument alone supplies auxiliary primes at every index. Both use a global square-product hypothesis and leave open its general replacement. Only the sign correlation inequality is checked in Lean here.

## 6. Allowing a nonzero narrow class rank

For **even $PQ$** and $Q\not\equiv2\bmod4$, the short-product bound works for $p,2p$ under a weaker rank hypothesis. Let $r$ be the narrow binary class rank of $K$. If $d\ge5\cdot2^r$, failure still implies $\log |P|\ll d+\sqrt d\log(2|Q|)$. The quantitative formulas apply with $m$ replaced by $2d$.

Indeed the [unramified-ratio argument](local-dimension.md#2-global-upper-bound) puts the $B_i$ into at most $2^r$ square classes. The reference factors for even $PQ$ all belong to a common class. For $2+\eta_i$ this follows from $2+\eta_i=\eta_{i/2}^2$ with division modulo $p$, and for $2-\eta_i$ from the square ratios of the uniformizers. If the class sizes are $b_j$, there are
$$
 \sum_j\binom{b_j}{2}\ge\frac d2\left(\frac d{2^r}-1\right)\ge2d
$$
square pairs by Cauchy–Schwarz. Keep any $2d$ of them and repeat §§2–4 through the norm bound. The explicit product lists in §1 still use full rank to force their common divisor.
