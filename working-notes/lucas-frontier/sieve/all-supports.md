# Almost every support works for every positive exponent vector

**Proof draft for independent review.** Fix coprime nonzero integers $P,Q$. Let $\alpha,\beta$ be the roots of $X^2-PX+Q$ with $\alpha/\beta$ not a root of unity. For
$$
 U_0=0,\quad U_1=1,\qquad U_{n+2}=PU_{n+1}-QU_n
$$
a witness at $n$ is a prime outside $\Delta=P^2-4Q$ whose first positive index of divisibility is $n$ and whose valuation in $U_n$ is odd.

Call a squarefree integer $R$ **bad** if even one index $n$ with $\operatorname{rad}(n)=R$ lacks a witness. We propose
$$
 \#\{R\le X:R\text{ bad}\}\ll_{P,Q} X(\log X)^{-1/1000}. \tag{1}
$$
Every exponent may start at **one** and there is no upper bound. Equivalently, for almost every squarefree $R$ ordered by size, every positive exponent vector on its primes works simultaneously. Both real and complex roots are allowed.

For example, for $R=30$ one must cover $2^a3^b5^c$ for every $a,b,c\ge1$. This support is bad for $P=1,Q=2$. At $(1,1,1)$ the term is $U_{30}=-5^2\cdot11\cdot89$, with those primes already present at 6, 10 and 15 respectively.

![One bad exponent vector disqualifies its whole support.](all-supports.svg)

**Stronger version.** For squarefree $R,S$ write $D(R,S)=RS/\gcd(R,S)^2$. This is the product of the primes added or removed in passing from one set to the other. Call $R$ exceptional if some bad $S$ satisfies
$$
 D(R,S)\le\exp((\log R)^{0.03}).
$$
We propose the uniform estimate, for large $T$,
$$
 \sup_{N\ge1}
 \frac1N\#\{j\le N:\text{some exceptional }R>T\text{ divides }j\}
 \ll_{P,Q} (\log T)^{-1/1000}. \tag{2}
$$
Thus (1) holds even for exceptional $R$, by taking $T=\sqrt X$ and counting smaller $R$ trivially. The constants and the onset of these estimates can depend on the sequence. The logarithmic saving gives no useful numerical cutoff.

For instance for any fixed finite list of primes, almost every sufficiently large squarefree $R$ allows **all** additions and deletions from that list and **all** positive exponents on the resulting primes. In (2), a bad index need never divide the sampled integer $j$. Only the starting prime set must occur in it.

**Distance from Granville.** The [question in §7](https://arxiv.org/abs/1212.6306) asks for only finitely many failed indices for each sequence. In view of [fixed-support finiteness](free-prime.md), this is equivalent here to finitely many bad supports. For example, even an infinite list of bad primes growing at least by repeated squaring would be compatible with both estimates. For large $R$ a changed support consisting of a single prime must retain that prime from $R$, and it exceeds $\sqrt R$. A reciprocal sum over that sparse list then suffices. This proof does not establish finiteness.

**More uniformity.** [Section 7](#7-the-coefficients-may-vary-too) allows every admissible pair $|P|,|Q|\le(\log R)^A$ simultaneously, for any fixed $A>0$. The bound is in terms of the original support.

See the [sharper bound for few primes](few-supports.md), the [Lehmer extension](lehmer-support.md) and the [application to domino tilings](support-domino.md).

## What changes in the sieve

The earlier [index-density argument](../../../dominoes/lucas-density.md) counts individual integers. Sparsely repeated indices could defeat a conclusion about entire supports. The [power-box argument](power-box.md) allows arbitrary prescribed exponents in a fixed number of coordinates, but its exceptional set can change with those exponents.

We combine two facts. A height argument bounds **every** exponent that we need to test once returning primes are set aside. And, in the character sum, the degree cost of the cofactor can be reduced to the cost of its radical. All its extra powers preserve the large prime component of a root of unity. We protect one more component in the one-variable case. This distinction lets us sum over exponent vectors even when the cofactor itself is huge.

## 1. Remove returns, then bound the exponents

In this section use $S=\operatorname{rad}(n)$ and $C_n=\Phi_n(\alpha,\beta)$, with $\Phi_n$ homogeneous in two arguments and the ordinary cyclotomic polynomial in one. We may ignore bounded $S$. By [cyclotomic reduction](return-rank.md#1-locate-the-old-factor), any prime $q$ dividing $C_n$ avoids $Q$, and the reduced ratio has order $H=n/q^{v_q(n)}$ dividing $q-1$ or $q+1$. For $q\nmid n$ this gives first occurrence at $n$ outside $\Delta$, and the valuation agrees with that in $U_n$.

Call a prime $q\mid\gcd(C_n,n)$ a return. For large $S$, a return has $q$ odd, $H>2$ and $q\nmid PQ\Delta$. Indeed $q=2$ requires odd part at most three, and order one or two forces $q\mid P\Delta$ and $S\le2q$. Thus $q$ first divides $U$ at $H$ and
$$
 H\mid q\pm1,\qquad S=q\operatorname{rad}(H).
$$

The number of possible returning supports $S\le X$ is $O_{P,Q}(X^{7/8})$. For each $H$, count $q$ by the minimum of $O_{P,Q}(H)$ from the nonzero term $U_H$ and $O(X/(H\operatorname{rad}(H)))$ from the two progressions and $H\le q+1$. Sum the former through $X^{1/4}$. For the rest use
$$
 \sum_{H\ge1}\frac{1}{\sqrt H\operatorname{rad}(H)}
 =\prod_l\left(1+\frac1{l(\sqrt l-1)}\right)<\infty .
$$
This estimate counts all exponents of $q$ at once.

After excluding returns, failure implies $C_n=\pm y^2$. For real roots $C_n>0$ by pairing conjugate primitive roots of unity. For complex roots and pure odd prime powers, use the [prime-power result](linear.md), so this case contributes only bounded supports. In every other complex case with large $S$ take any odd $l\mid n$ and write $n=l^j D$ with $D>1$. As in the [sign calculation](complex-pade.md#3-how-to-force-the-sign),
$$
 C_n=\frac{\Phi_D(\alpha^{l^j},\beta^{l^j})}
 {\Phi_D(\alpha^{l^{j-1}},\beta^{l^{j-1}})}
 \equiv 1\pmod l .
$$
The denominator is a unit since otherwise the ratio has order $D$ at $l$ and $l$ returns. If $l\mid Q$ this follows directly from coprimality. The congruence follows by Frobenius and symmetry, including $D=2$. Each prime of $y$ is $\pm1\bmod n$, so $y^2\equiv1\bmod l$. This excludes the negative sign.

By [the large repeated part argument for real roots](balanced-pade.md) and [its complex analogue](complex-pade.md), for some sequence-dependent constant every such failure satisfies
$$
 n\le C S\varphi(S)\le C S^2 . \tag{3}
$$
One can also use [the explicit height bound](height-gap.md) directly. Take $z=(\beta/\alpha)^{n/S}$, $F=\Phi_S$ in the root field. Then $F(z)$ is square since $\varphi(S)$ is even. The relative gap in that field is positive. For integer roots it follows from coprimality of the two absolute values, for irrational real roots from irrationality of the larger absolute value, and for complex roots from coprimality of a unitary divisor of $Q$ with its complement. See [the weight formulas](reciprocal.md#6-real-quadratic-roots). As the height of $z$ is a fixed positive constant times $n/S$, the bound gives (3).

## 2. A gap inherited by every support divisor

Choose $j$ uniformly in $[1,N]$. Work on one scale $X<R\le X^2$ with $R\mid j$, where $N\ge X$ (otherwise the range is empty). Write $L=\log X$, $W=\log L$, $E=\exp((2L)^{0.03})$. All logarithms here are natural.

We may exclude any $R$ within the allowed changes of a returning $S$, at probability cost $O(X^{-1/8+o(1)})$. Indeed on a dyadic interval $V<R\le2V$ the changed support satisfies $V/E<S\le2VE$. For fixed squarefree $D=D(R,S)\le E$ toggling the primes of $D$ is an involution. Thus at most $O(E(VE)^{7/8})$ choices of $R$ arise, each with probability at most $1/V$. Sum over dyadic $V$. Bounded $S$ are impossible here for large $X$.

Use the [gap estimate](../../../dominoes/lucas-audit.md#4-a-sharper-tail-estimate-suggested-by-the-audit) with
$$
 t_i=L^{0.04}90^i,\qquad 0\le i\le J=\lfloor0.21W\rfloor .
$$
Except with probability $O(L^{-1/1000})$, there are at most $5W$ prime factors of $j$ up to $X^2$, counted with multiplicity, and for some $i<J$ the product of its prime powers below or at $e^{t_i}$ is at most $e^{2t_i}$ and no prime of $j$ lies in $(e^{t_i},e^{90t_i}]$.

Here are the details to locate the quantitative input. The count cutoff follows from the moment of $(3/2)^{\Omega_{X^2}(j)}$ in the [original argument](../../../dominoes/pell-tail.md). In the independent model with $\Pr(V_p\ge a)=p^{-a}$, put $H_i=\sum_{p\le e^{t_i}}V_p\log p/t_i$ and $H=\sum_{i<J}H_i$. Each coefficient of $V_p$ in $H$ is bounded by $D_0=90/89$, and their sum weighted by $1/p$ is $J+o(1)$ by Mertens. Convexity in the geometric generating functions gives
$$
 \log\mathbb E e^{H/10}\le J(e^{D_0/10}-1)/D_0+O(1).
$$
Thus $H>1.11J$ costs $O(e^{-0.00576J})$. Otherwise at least $0.445J$ trials have $H_i\le2$. At each such trial, selected before revealing the next interval, emptiness has conditional probability at least $1/92$ by Mertens' product formula. The probability of reaching and failing the first $\lceil0.445J\rceil$ such trials is at most $\exp(-0.445J/92)$ by induction. Both exponential rates times $0.21$ exceed $1/1000$.

The [Bonferroni comparison](../../../dominoes/pell-tail.md#2-getting-a-success) transfers the bound for the union of failed valuation vectors of total size at most $5W$. Indeed $Z_0=e^{t_J}$ satisfies $Z_0^{O(W)}=X^{o(1)}$ since $0.04+0.21\log90<0.985$. For any such vector with product $m\le Z_0^{5W}$, write $j=mu$ and exclude all primes through $Z_0$ from $u$. Truncation at an even integer near $100W$ gives an upper bound. Relative to $1/m$, the errors from floors and the exponential series tail are at most $X^{-1+o(1)}$ and $\sum_{k\ge 99W}W^k/k!$, respectively. Both are negligible even relative to $\prod_{p\le Z_0}(1-1/p)\gg e^{-W}$. Thus the comparison is uniform before summing over vectors.

For a successful $i$ put $Y=e^{30t_i}$. Every candidate $R$ has the form
$$
 R=B_0\prod_{u=1}^r p_u,\quad B_0\le Y^{1/15},\quad
 p_u>Y^3,\quad 1\le r\le5W ,
$$
with distinct primes $p_u$. The small part is $X^{o(1)}$, so at least one large prime occurs. Since $E<e^{t_i}$, **the same large primes** occur in every changed support $S$. Thus
$$
 S=B\prod_{u=1}^r p_u,\quad B\le E B_0\le Y^{1/15+o(1)},\qquad
 n=M\prod_{u=1}^r p_u^{a_u},\quad \operatorname{rad}(M)=B.
$$
By (3) each exponent in $n$ is $O(L)$. We will sum over all these choices.

## 3. Auxiliary primes, including the case of one large prime

Write $g=\alpha/\beta$, $C_0=16|P^2\Delta|$. Choose a prime $d\in[L^{0.035},2L^{0.035}]$ absent from $B$. This is possible by the prime number theorem since $\omega(B)\le5W+\log E/\log2$. For some $Y^{0.99}\le Z\le Y$ there are $\gg Z/(d\log Z)$ primes satisfying
$$
 Z/2<\ell\le Z,\quad \ell-1=sR_*,\quad C_0d\mid s,\quad
 R_*>Z^{3/5}\ \text{prime},\quad
 g^s\ne1,\quad g\notin(\mathbb F_\ell^\times)^d .
$$
Here $g$ is reduced at either choice of the roots in $\mathbb F_\ell$, which exist by the progression. All these primes avoid $2PQ\Delta$ for large $X$.

Indeed the [auxiliary-prime estimate](../../../dominoes/lucas-density.md#2-uniform-supply-of-auxiliary-primes) applies before the last condition on each dyadic interval in that range. Its modulus may be as large as a fixed power of $\log Z$, as $C_0d$ is here. One can take $A=P^2$, $k=2d$ there. The aggregate weight $\sum(\log\ell)/\ell$ is $\gg\log Y/d$. For the last condition use the [weighted splitting argument](../../../dominoes/lucas-gaps.md#2-a-useful-supply-of-primes) in
$$
 K=\mathbb Q(\sqrt\Delta,\zeta_d,g^{1/d}).
$$
For large $d$ this field has degree at least $d(d-1)$ by Northcott finiteness and the norm through the prime-to-$d$ cyclotomic extension. Its root discriminant is polynomially bounded in $d$ by adjoining $d$th roots of $\alpha$ and $\beta$ separately. Discarded primes split completely there because conjugation sends $g$ to itself or its inverse. The Dedekind zeta estimate in the linked argument gives discarded weight
$$
 O(\log Y/d^2+\log d)=o(\log Y/d)
$$
since $\log Y\ge30L^{0.04}$. One dyadic interval therefore suffices. Keep one prime per $R_*$, leaving $J_*\gg Z^{3/5}/(d\log Z)\ge Y^{0.59}$ tests for large $X$ (decreasing the implicit constant if needed).

Write $g^{M/B}=\gamma\zeta$ with $\gamma^s=1$ and $\zeta$ of order $R_*$. The order at $R_*$ survives since every prime of $M/B$ divides $B<R_*$. Also $d\mid\operatorname{ord}(\gamma)$ since $g$ was a nonpower and $d\nmid M/B$. Only the one-variable argument will use this second fact.


## 4. Reducing the degree to the radical

Fix $B,M,r$ and the exponents $a=(a_1,\ldots,a_r)$. Consider one test. For the corners $b\in\prod_u\{a_u-1,a_u\}$ set $m_b=\prod_u p_u^{b_u}$ and $\epsilon_b=(-1)^{\sum_u(a_u-b_u)}$. Adjoining the large primes gives
$$
 C_n=\beta^{\varphi(n)}\prod_b\Phi_M(g^{m_b})^{\epsilon_b},
 \qquad
 \Phi_M(X)=\Phi_B(X^{M/B}).
$$
The second identity follows by repeatedly using $\Phi_{lp}(X)=\Phi_l(X^p)$ for primes $p\mid l$. Thus, however large $M$ is, only $\Phi_B$ occurs in our test.

Let $\chi$ be the quadratic character in $\mathbb F_\ell$. Fix unit residues $p_u\bmod s$ and vary $x_u=p_u\bmod R_*$ independently in $\mathbb F_{R_*}^\times$. For $x^b=\prod_u x_u^{b_u}$ and $G_b=\gamma^{m_b}$, put
$$
 A(x)=\chi\left(\prod_b\Phi_B(G_b\zeta^{x^b})\right).
$$
Every factor is nonzero since the argument has order divisible by $R_*>B$. The $G_b$ are constant. The prefactor is a square since $\varphi(n)$ is even, and inversion has no effect on $\chi$. Thus $C_n=y^2$ requires $A(x)=1$. We use formal residue classes even when they contain no prime tuple in the given intervals.

We show that at least $2^{-r-3}$ of these $x$ fail the test. The following changes separate one corner as in the [power argument](power-box.md#3-isolating-the-varying-part).

**Several variables.** For $r\ge2$ choose a corner $c$ and vectors $v_j$, $1\le j\le h\le r+1$, with $D_j=c\cdot v_j>0$ such that every other corner is orthogonal to some $v_j$.

* If all $a_u=1$, use $c=a$ and the coordinate vectors.
* Otherwise arrange $a_1\ge2$ and set $c=(a_1-1,a_2,\ldots,a_r)$. For $u>1$ put $(1-a_u,a_1-1)$ in positions $(1,u)$, zeros elsewhere. This kills corners with $b_1=a_1-1,b_u=a_u-1$. Its dot product with $c$ is $a_1-1$.
* For the corners with $b_1=a_1$ use $(-w,a_1,0,\ldots,0)$ for $w=a_2,a_2-1$. Their dot products with $c$ are $a_2,a_1+a_2-1$.

Set $D'=\prod_j D_j$ and $z=x^c$. The values of $z$ are uniform in a subgroup $H_*$ of index at most $D'$ since $\gcd(c_1,\ldots,c_r)$ divides every $D_j$. For a $D'$th power $\lambda$ in $\mathbb F_{R_*}^\times$, take $u_j^{D_j}=\lambda$. Apply each of the commuting changes $x_i\mapsto x_i u_j^{(v_j)_i}$ or leave it out. Multiply the $2^h$ resulting values of $A$. Every unwanted factor occurs in identical pairs, leaving
$$
 F(z)=\chi\left(\prod_{I\subseteq\{1,\ldots,h\}}
       \Phi_B(G_c\zeta^{z\lambda^{|I|}})\right).
$$

**One variable.** Of $a_1-1,a_1$ just one, say $b$, is odd. Multiply $A(x)A(-x)$ to cancel the even corner. Here $z=x^b$, $D'=b$, $H_*$ is the subgroup of $b$th powers and we use $h=0$ below. The product is
$$
 F(z)=\chi\left(\Phi_B(G_b\zeta^z)\Phi_B(G_b\zeta^{-z})\right).
$$
Crucially $G_b^2$ is not a $B$th root of unity. Its order is divisible by the odd prime $d$ absent from $B$, as $p_1$ is a unit modulo $s$.

## 5. Bounding the bias

In both cases $D'\le\exp(O(W^2))$. Choose distinct primes $t,T',l_1,\ldots,l_m$ with $m=100D'$, all at most $\exp(W^3)$, avoiding $sB$, in one coset of the $D'$th powers modulo $R_*$. This is possible by the prime number theorem and pigeonholing over at most $D'$ cosets, since $\omega(sB)=O(\log Y)=\exp(O(W))$. Use $\lambda=T'/t$ in the several-variable case. Since all $D'$th powers lie in $H_*$, the cosets $H_* /(t^h l_i)$ coincide. By averaging on that coset and then Cauchy–Schwarz,
$$
 |\mathbb E_{z\in H_*}F(z)|^2\le
 D'\,\mathbb E_{u\in\mathbb F_{R_*}^\times}
 \left|\frac1m\sum_{i=1}^m F(t^h l_i u)\right|^2.
$$
The diagonal costs $D'/m=1/100$. In an off-diagonal pair $i\ne j$, replacing $\zeta^u$ by $y^s$ for uniform $y\in\mathbb F_\ell^\times$ adds the identity, changing the mean by $O(1/R_*)$.

For several variables the resulting polynomial inside $\chi$ is the product of the factors
$$
 \Phi_B\left(G_c y^{s l_k t^{h-v}(T')^v}\right),
 \qquad k=i,j,\quad 0\le v\le h
$$
with multiplicities $\binom hv$. It has a simple nonzero root over the algebraic closure. Indeed take a primitive $B$th root $\omega$ and solve
$$
 y^{s l_i(T')^h}=\omega/G_c.
$$
The right side has order dividing $Bs$. Take a solution of order prime to $l_i T'$ first, by inverting the $l_i(T')^h$ power on that part of the group of roots of unity. Multiply by a primitive $l_i(T')^h$th root. The $l_i$ component prevents a zero in list $j$, and the $(T')^h$ component prevents one at $v<h$ in list $i$. The factor at $v=h$ occurs once and is separable since $\ell$ divides none of the relevant integers.

For one variable the two factors in each list have arguments $G_b y^{\pm s l_k}$. Clear the negative powers by multiplying by $y^{s(l_i+l_j)\varphi(B)}$, a square as $s$ is even. Choose a root of $y^{s l_i}=\omega/G_b$ with order divisible by $l_i$ as above. It avoids list $j$. In the other factor in list $i$ the argument is $G_b^2/\omega$, which is not a $B$th root. This again gives a simple root.

The polynomial degree in either case is bounded by
$$
 2^{h+2} B s\exp(O(W^4))
 \le Z^{0.4+1/(15\cdot0.99)+o(1)}< Z^{0.48}.
$$
The quadratic character bound of Weil (e.g. Lidl and Niederreiter, *Finite Fields*, 2nd ed., Theorem 5.41) gives absolute mean $O(Z^{-0.02}+1/R_*)$. After multiplication by $D'$ this is still $o(1)$. In particular $|\mathbb E_{H_*} F|\le1/2$ for large $X$. At least a quarter of the products are negative. All changes preserve uniform measure, so the union bound on the at most $2^{r+1}$ factors $A$ gives the claimed failure fraction.


## 6. Counting all the choices at once

Group the large primes in dyadic intervals $[U_u,2U_u)$ of lengths $U_u>Y^3/2$. Count first over the full integer box. For each auxiliary prime use the score
$$
 \mathbf1_{\{A(x)=-1\}}-\Pr_x(A(x)=-1)
$$
on unit residues modulo $\ell-1$, with the probability taken at fixed residues modulo $s$. Give score zero if any coordinate is a nonunit. At a prime tuple coming from a failure every score is $\le-2^{-r-3}$, because the large primes exceed every period.

The mean product of two different scores on a complete common period is zero. Indeed each large prime $R_*$ divides neither the other large prime nor either small part $s$, by their sizes. Fix both small residues and average independently over the two large components. Centering still gives zero with the zero extension. The common period is at most $Y^2$, so replacing uniform residues by a uniform point of the box costs $O(rY^2/\min U_u)=O(r/Y)$ in each mixed mean, by summing the discrepancies of the coordinate distributions. Since $J_*\le Y$, the second moment of the sum of scores is $O((1+r)J_*)$. The number of failing tuples in the box is therefore
$$
 \ll (1+r)4^r Y^{-0.59}\prod_u U_u .
$$

Sum **before conditioning** on any gap. Each candidate $R$ divides $j$ with probability at most $1/R\le1/(B_0\prod U_u)$. For fixed $B_0$ and $i$ the total number of choices of changes, lifts and boxes is bounded by
$$
 E\cdot( C_1 L )^{5W+\log E/\log2}
 \cdot\sum_{1\le r\le5W}( C_1 L )^r
 =\exp(O(W^2+W L^{0.03}))=Y^{o(1)} .
$$
Here the changes specify $B$ uniquely, the exponent choices specify $M$ and $a$ on the resulting primes, and the last factor allows all dyadic intervals through $X^2$. We only need $B_0$ with $\omega(B_0)+r\le5W$. The harmonic sum over $B_0\le Y^{1/15}$ costs $O(\log Y)$. Thus the total for each $i$ is at most $Y^{-1/2}$ for large $X$. Sum over $O(W)$ trials and restore the two exclusions from §2. This gives $O((\log X)^{-1/1000})$ for the whole scale.

Finally sum over $X=T,T^2,T^4,\ldots$. The errors form a convergent geometric series, proving (2).

## 7. The coefficients may vary too

Fix $A>0$. Call a squarefree $R$ exceptional now if there exist **any** coprime nonzero $P,Q$ with nontorsion root ratio and
$$
 \max(|P|,|Q|)\le(\log R)^A
$$
and **any** squarefree $S$ within the changes allowed in (2), for which at least one exponent vector lacks a witness for that sequence. Then (2) holds with implied constant depending only on $A$. In particular **one set of density one among squarefree integers** works simultaneously for all indicated sequences, both signs of the discriminant and all exponents. Witnesses may differ from case to case. We do not put $\log n$ in place of $\log R$.

Here are the uniformity checks. On our scale all coefficients are bounded by $(2L)^A$. Allowing all pairs costs $L^{O_A(1)}$ in the two union bounds, for returns and for boxes. This is harmless because the prime gap is imposed only once on $j$, independently of the coefficients.

**Clipping exponents.** Order one or two at an index prime forces $S\le 2|P\Delta|=L^{O_A(1)}$, impossible for $S>X/E$. The bound on prime factors of $U_H$ becomes $O_A(HW)$ by the recurrence. In the pure prime case with complex roots the [explicit threshold](linear.md) $13Q/2$ is $L^{O_A(1)}$.

For positive squares use the explicit height estimate from §1. Write $a,b$ for the roots, $|a|\ge|b|$, and $t=n/S$. The height of $(b/a)^t$ is at least a fixed positive constant times $t$ by Northcott finiteness in degree at most two. In the following formulas one can use natural logs throughout the ratios. The [small-place weights](height-gap.md) give the following minimum gaps from half the total weight.

Minimize over positive unitary divisors, denoted by $u\parallel m$.

* **Integer roots.** $\min_{u\parallel |b|}|\log u/\log|a|-1/2|$.
* **Irrational real roots.** $\min_{u\parallel |Q|}|\log u/(2\log|a|)-1/2|$.
* **Complex roots.** $\min_{u\parallel Q}|\log u/\log Q-1/2|$.

For the first two rows we can take the complement of any subset containing the small real place, leaving only finite places. For integer roots these are supported on $b$, and for irrational roots the prime ideals dividing $b$ contribute half the corresponding log prime powers in $Q$. The complex row has no small infinite place.

Each gap is at least $L^{-O_A(1)}$. In the first and last rows use integer separation of $u^2$ from $|a|$ or $Q$, respectively, with equality impossible by coprimality. In the middle row use $|u-|a||\ge 1/(u+|b|)$, by taking the nonzero integral norm of $u-\operatorname{sgn}(a)a$. All the quantities compared are at most polynomial in $L$. Thus (3) becomes $n\le L^{O_A(1)} S^2$ and all exponents remain $O_A(L)$.

**Enough split primes.** The single progression of §3 can cost too much as $\Delta$ grows. Instead choose $d$ also avoiding $2PQ\Delta$, possible since there are only $O_A(W)$ extra forbidden primes. Require
$$
 \ell\equiv1\bmod 4d,\qquad (\Delta/\ell)=1 .
$$
The classes modulo $m=4d|\Delta|$ satisfying these conditions form at least half the unit classes lying over $1\bmod 4d$, since the quadratic character on that subgroup has kernel of index at most two. The roots lie in the prime field. Only $4d\mid s$ and splitting were needed in the local tests.

On every dyadic interval from §3, $m$ is bounded by a fixed power of $\log Z$. In **each** such class the auxiliary-prime argument supplies $\gg_A Z/(\varphi(m)\log Z)$ primes before the $d$th power test. We spell out why changing the class is legitimate. The initial sum of $\log(\ell-1)$ is asymptotic to $Z/(2\varphi(m))$. For primes $q\nmid m$, the requirements $q^j\mid\ell-1$ specify one reduced class modulo $mq^j$ by CRT. The Bombieri–Vinogradov estimate takes a maximum over reduced classes, and Brun–Titchmarsh is uniform in the class. Thus the fractions used by first powers through $Z^{0.49}$ and from there through $Z^{0.60}$ are at most $0.49+o(1)$ and $2\log(0.51/0.40)+o(1)$ respectively, with sum below one. Higher powers contribute lower order as in the linked proof. For $q\mid m$ the forced powers cost at most $\log m$ per prime $\ell$, and excess $e$ above $v_q(m)$ either is impossible or specifies one progression modulo $mq^e$. The geometric sum of the excess costs is bounded as in the original class. The $g^s=1$ exclusion costs $O_A(Z^{4/5}W)$ primes in total, by the product of $U_s$ through $Z^{2/5}$. This is negligible even for one class.

Summing the retained classes gives weight $\gg_A(\log Y)/d$. In the splitting estimate for $K$, a $d$th root of $g$ in $\mathbb Q(\sqrt\Delta)$ would have degree at most two and height $O_A(W/d)=o(1)$, impossible uniformly by Northcott. Norm descent preserves the nonpower over the cyclotomic extension. The log root discriminant is $O_A(W)$, since the base lies in the cyclotomic field of conductor $m$ and each of the two radical steps increases the root discriminant by at most $d$ times the maximum of one and the largest absolute conjugate of its radicand. Hence the discarded weight is
$$
 O_A((\log Y)/d^2+W)=o((\log Y)/d).
$$
The remaining estimates of §§3–6 are unchanged. This proves the simultaneous version.


### Larger changes in the prime set

The exponent $0.03$ is just a convenient fixed choice. For **any fixed** $0<\varepsilon<1$ allow
$$
 D(R,S)\le\exp((\log R)^{1-\varepsilon})
$$
and replace the saving $1/1000$ in (2) by $\varepsilon/1000$, with constants allowed to depend on $\varepsilon$. Indeed take
$$
 E=\exp((2L)^{1-\varepsilon}),\quad
 t_i=L^{1-0.96\varepsilon}90^i,\quad J=\lfloor0.21\varepsilon W\rfloor,\quad
 d\asymp L^{1-0.965\varepsilon}.
$$
We still have $t_J\le L^{1-0.015\varepsilon}$, $W\log E=o(d)$ and $dW=o(t_0)$. These are the margins needed for the Bonferroni comparison, the choice of $d$, the weighted loss and the cost of the union in §6. The two exponential rates in §2 now yield the stated saving. The return estimate is unchanged since $E=X^{o(1)}$. This does not allow a fixed positive power of $R$ as the budget.

## What the uniform tail buys

There is a **positive natural density** of integers $j$ for which every index $n>1$ supported on the primes of $j$ has a witness. This includes indices arbitrarily larger than $j$. To see it, avoid every bad support $R>1$ as a divisor of $j$. Avoiding a finite list is periodic and (2) bounds the error from truncation, hence the density exists. Choose a fixed cutoff making the tail probability at most $1/2$. The finite initial avoidance event has positive density, since residue one modulo the product works. In a uniform residue system modulo the least common multiple, the truncated valuations at distinct primes are independent. Avoidance of the initial list and avoidance of any finite further list are both decreasing in these valuations, hence positively correlated by the one-coordinate monotone covariance inequality and induction. Thus their joint density is at least half the initial density. Take the limit over further lists as in the [Pell argument](../../../dominoes/pell-tail.md#4-consequences).

This conclusion allows small bad supports to exclude a positive fraction of $j$. In particular $R=1$ must be left out because $U_1=1$. This last assertion is per fixed sequence. A uniform threshold over sequences or an effective list of bad supports would require more.

## Checks and dependencies

Run [the elementary audit](audit_all_supports.py) with Python 3.10+, SymPy, [power-box.py](power-box.py) in the same directory, and assertions enabled. The [recorded output](audit_all_supports.txt) covers 6,240 local cases. The script compares two evaluations of the local test, checks the changes of variables, and exercises small examples.

For a sequence fixed in advance one can alternatively omit [the prime-power bound](linear.md) by using [the tower estimate](tower-signs.md). For a nearby bad prime support $S=p$ one has $p\mid R$ and $p>\sqrt R$ for large $R$, so the sum of reciprocals of those primes above $\sqrt T$ is $O((\log T)^{-1/2+o(1)})$ by partial summation. This alternative is only for the fixed-sequence assertion.

These computations do not verify asymptotic estimates. The gap transfer, auxiliary-prime supply, weighted splitting estimate, prime-power result and height estimates cited above are inputs to this paper proof. The [Lean formalization of Padé determinants](normal-lean.md) concerns a related algebraic step. It does not certify this sieve or the density theorem.

Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex assisted with the mathematics, exposition and checks. No priority claim is made.
