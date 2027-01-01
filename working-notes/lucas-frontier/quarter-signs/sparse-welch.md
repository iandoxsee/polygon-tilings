# Short square relations and a moment estimate

[Lean](SparseWelch.lean) · [Audit](audit-moment-gap.py) · [Output](audit-moment-gap.txt) · [Earlier Welch argument](welch-gap.md) · [Projected tests](projected-collapse.md) · [Rank bounds](minus-rank.md)

**Paper argument.** Even when individual conjugate factors have different square classes, many short products can have the same class. Relative square roots provide sign vectors. A moment estimate uses the interval containing all conjugates to reduce the determinant bound.

## 1. Uniform conclusions

Take $p\ge17$ prime, $n=p$ or $2p$, $d=(p-1)/2$, admissible $P,Q$ with $Q\not\equiv2\bmod4$. For even $PQ$ let $r$ bound the binary rank of the ratios $B_i/B_j$ at failure, with $B_i=P^2-c_iQ$, $c_i=2\pm(\zeta_p^i+\zeta_p^{-i})$. For $1\le k\le d$,
$$
 \binom dk\ge 2^r\cdot2d
 \quad\Longrightarrow\quad
 \text{failure forces }\log |P|\ll k^2 d+\sqrt d\log(2|Q|).
$$
Thus triples permit roughly twice the binary rank allowed by the earlier pair count.

For **all admissible $P$**, either correction, either discriminant sign, and $Q\not\equiv2\bmod4$, the following results at **both** $p$ and $2p$ use the cited arithmetic inputs. The last two columns give exponents $b$ for $|Q|\le2^b$. The previous bounds for the last three rows omitted one corrected even-$P$ case.

| $p$ | $k$ | $m$ | $a$ | $H$ | $E$ | Old $b$ | New $b$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
|73|2|630|21|35|6059|672|719|
|89|2|946|26|32|5186|621|663|
|127|2|1953|36|27|3543|290|326|
|257|2|8128|70|18|1691|31|57|
|337|2|588|90|22|2812|19|74|
|1009|2|1764|262|33|5468|7|52|
|1021|3|85853|267|34|5489|7|10|

The [one-unit check](trace-screen.md) covers the remaining coefficient row for these seven primes with no size restriction.

## 2. Choosing the products

Assume $P^2\ge8|Q|$. All $B_i$ are totally positive. The $k$-element subsets yield products in at most $2^r$ classes by taking ratios. For $m>d$ distinct subsets in one class, choose a reference product $C$ there and form the signs of $\sqrt{CC_I}$ for each product $C_I$. By [sign correlation](welch-gap.md#2-finding-the-signs), two agree after an optional reversal at at least $a$ embeddings, where $a$ is the least integer $\ge d/2$ satisfying
$$
 (2a-d)^2(m-1)\ge d(m-d).
$$
Multiplying the two roots and dividing out $C$ and common factors gives an integral square root $y$ of a nonempty product with $2j\le2k$ factors, positive at these embeddings. [sparseCorrelation](SparseWelch.lean) combines pigeonholing and correlation for given labels and sign vectors.

The first four rows use [full signatures](individual-collapse.md#2-arithmetic-input), hence all pairs. The last three use the [annihilators](projected-collapse.md#2-keeping-every-good-odd-order) and [rank bounds](minus-rank.md) $6,8,8$. Indeed let $v=[U_1]$ in the projected normalization with cyclic shift $\sigma$. For even $PQ$ the $U_i$ and $B_i$ have identical ratio classes. The annihilator $A$ is coprime to $1+X$, so $(1+\sigma)v$ generates the same cyclic module as $v$, of dimension bounded by the ratio rank.

* At $337$ only order 21 is bad. Its binary factors have degree 6. The minimal polynomial divides $X^{21}-1$.
* At $1009$ the bad orders are 3 and 63 with binary degrees 2 and 6. If an order-63 factor occurs the minimal polynomial is squarefree and divides $X^{63}-1$. Otherwise it divides $X^{12}-1$ since the order-3 multiplicity is at most four.

In both cases each class repeats at least eight times, giving $7d/2$ or more square pairs. At $1021$ use $\lfloor\binom{510}3/256\rfloor$ triples. For odd $PQ$ positivity already contradicts the [full](individual-collapse.md#5-an-empty-range-from-the-product) or [projected](projected-collapse.md#3-from-the-annihilator-to-a-finite-test) twist signatures.

## 3. The moment estimate

Put $F(T)=\prod(1-c_iT)$ over the $2j$ selected factors, $S(T)=\sqrt{F(T)}=\sum s_iT^i$ with constant one. Then $4^is_i$ is integral and $|s_i|\le2^k4^i$ at every embedding by the binomial series and Cauchy's estimate on the circle of radius $1/4$.

Define $\mathcal L(z^i)=s_{k+1+i}$. At each embedding
$$
 |\mathcal L(W)|\le (4/\pi)4^k\max_{z\in[0,4]}|W(z)|.
$$
Indeed this is the integral of $z^k S(1/z)W(z)$ divided by $2\pi i$ around the segment, by expansion at infinity. The branch extends to the complement since the number of roots is even. Shrink the contour to the segment. Both boundary values of $z^{k-j}\sqrt{\prod(z-c_i)}$ have modulus at most $4^k$, including at endpoints.

Use the monic integral basis $C_0=1$, $C_i(z)=2T_i((z-2)/2)$ for $i>0$, with $T_i$ Chebyshev. Its absolute values on the segment are at most two and $\|C_i\|_1\le5^i$ by the recurrence and first two cases.

Take $H\ge k$, $h=H-k$, $J=2H-k+1$. Solve
$$
 \sum_{c=0}^h v_c\mathcal L(C_b C_c)=0,\qquad 0\le b<h
$$
by signed maximal minors of independent rows as in [the earlier construction](welch-gap.md#3-an-integral-approximation-with-explicit-constants). Entries have house at most $8\cdot4^k$. We need to clear denominators for **both** polynomials in the approximation.

Every entry $\mathcal L(C_bC_c)$ multiplied by $4^{k+1+b+c}$ is divisible by two in the ring of integers. Indeed $4^i s_i$ is even for $i>0$ because $4^j\binom{1/2}{j}=(-1)^{j-1}2\operatorname{Catalan}_{j-1}$ for $j\ge1$. The moment uses only positive indices, through $k+1+b+c$.

For rank $q\le h$ take $q$ independent rows and $q+1$ columns containing $q$ independent ones. Denote by $w_c$ the signed minor omitting the selected column $c$, taking zero outside the selected columns. For rank zero select just column zero and use the empty minor one. In each term of $w_c$ the sum of the denominator exponents is bounded by
$$
 q(k+1)+\sum_{b=0}^{h-1}b+\sum_{i=0}^h i-c
 = h(H+1)-c-(h-q)(k+1).
$$
There are $q$ factors supplying a two each. Hence $4^{h(H+1)}w_c$ is divisible by $4^c2^h$, since $2^q4^{(h-q)(k+1)}\ge2^h$. Taking
$$
 v_c=2^{-h}4^{k+h(H+1)} w_c
$$
gives a nonzero solution vector with $4^{k+c}\mid v_c$.

Set $V(T)=T^h\sum_c v_c C_c(1/T)$. Its coefficient norm is bounded by
$$
 D=2^{2k+h(2H+1)} h!(8\cdot4^k)^h(h+1)5^h.
$$
Replacing $C_b$ by $z^b$ in the conditions shows the coefficients of $VS$ in degrees $H+1$ through $J-1$ vanish. Let $U$ be its truncation through degree $H$. For $0\le i\le h$ only columns $c\ge h-i$ contribute to $[T^i]V$, hence $4^{H-i}$ divides that coefficient. Every contribution to $[T^j]U$ for $j\le H$ is therefore integral, since the remaining factor $s_{j-i}$ has denominator dividing $4^{j-i}$. In particular $U,V$ and $U^2-FV^2$ all have algebraic integer coefficients.

## 4. Norm calculation

Each coefficient of $VS$ in degree $i$ has house at most $2^kD4^i$. The nonzero polynomial $U^2-FV^2$ has coefficient norm less than $(8\cdot2^k D4^H)^2$ by geometric summation and $\|F\|_1\le5^{2k}$. If $P^2$ is at least that bound the polynomial cannot vanish at $x=Q/P^2$ by the [denominator argument](welch-gap.md#3-an-integral-approximation-with-explicit-constants).

Thus $P^{2H}(U(x)-V(x)y/P^{2j})$ is a nonzero algebraic integer. The parenthesis is bounded by $8\cdot2^kD$ at every embedding, gaining a factor $(4|x|)^J$ at the $a$ favorable ones by summing the tail. Taking norms gives
$$
 (P^2)^{aJ-dH}\le (8\cdot2^k D)^d(4|Q|)^{aJ}.
$$
For $m\ge2d$ choose $H=\lceil4k\sqrt d\rceil$. Then $aJ-dH\ge kd$, $aJ=O(kd^{3/2})$ and $\log D=O(k^2d)$, proving §1.

For the table put $u=\lceil\log_2D\rceil$, $g=aJ-dH>0$,
$$
 E=\max\left(b+3,2(3+k+u)+4H,
 \left\lceil((3+k+u)d+(b+2)aJ)/g\right\rceil\right).
$$
Thus failure gives $P^2\le2^E$. The audit checks $M=2^{\lceil E/2\rceil}$ satisfies $2^b M(M^2+4\cdot2^b)<2^{\text{product bits}-1}$ for the same prime products as the prior tables, contradicting the forced displacement divisibility. Only sign selection is formalized here.
