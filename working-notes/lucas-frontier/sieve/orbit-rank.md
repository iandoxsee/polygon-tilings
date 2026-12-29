# Almost every character would have to occur

**Proof draft for review.** Keep the complex-root hypotheses of [the returning-prime argument](quartic-return.md). Assume at least two odd primes divide the index. Consider an unbounded family of failures with largest index prime $q\to\infty$ and
$$
 \frac{t}{q\varphi(m)}\longrightarrow\infty,\qquad
 m=\operatorname{rad}(n),\quad t=n/m.
$$
This includes the cube-full problem. Indeed the quartic argument first applies there since $t\ge m^2$. It forces $n=Hq^a$ with $a\ge3$, $k=\operatorname{rad}(H)$, $H\to\infty$, $H\ge k^3$. Hence $t/(q\varphi(m))\ge H/k^2\to\infty$.

Write $d=(q-1)/2$, $L=\mathbb Q(\zeta_q)^+$ and $G=\operatorname{Gal}(L/\mathbb Q)$. By the quartic argument we have $n=Hq^a$, $k=\operatorname{rad}(H)$ and $q\equiv-1\bmod24$, so $d$ is odd. The **augmentation space** $I$ is the binary vector space of even subsets of $G$, added by symmetric difference. Its dimension is $d-1$. For the pieces $D_i$ of [the sign test](odd-return.md#2-how-many-square-classes) indexed by $G$, consider
$$
 \mathcal W=\left\{S\in I:\prod_{i\in S}D_i\text{ is square in }L\right\}.
$$

**Claim without any extra dyadic condition.** Along such a family, eventually either $\mathcal W=0$ or $\mathcal W$ is one irreducible binary $G$-module of dimension $h$, on which the generator has order
$$
 r=2^h-1\mid d,\qquad
 r^2\gg_{P,Q} t/\varphi(m).
$$
In this exceptional possibility $h$ is odd, $r/\sqrt d\to\infty$ and every prime $\ell\mid Q$ splits completely in the degree-$r$ subfield of $L$. Equivalently $\ell^{(q-1)/r}\equiv1\bmod q$ for all those primes. No claim is made that this possibility occurs.

**Cases with no exception.** The kernel must be zero if $a\ge5$, or if $a\ge4$ and $H$ is squareful (each prime occurs at least twice). Indeed the splitting property for any one $\ell\mid Q$ gives $\ell^{(q-1)/r}\ge q+1$, so $r\ll_Q q/\log q$. On the other hand
$$
 t/\varphi(m)\ge q^{a-2}H/k^2.
$$
This is $\gg q^2$ if $a\ge5$ since $k\le H\le q+1$, and likewise if $a\ge4$ and $k^2\le H$. These bounds conflict. In particular both cases automatically meet the growth condition once the return shape is known.

**Class-group consequence.** When $PQ$ is even or $3\mid t$, the dual of the narrow class group modulo squares must contain **every nontrivial irreducible binary representation** of $G$, with at most that one exception. In particular its 2-rank is at least $d-1$, or at least $d-1-h$ in the exceptional case. Sections 4–5 give a version for the remaining coefficients, with an explicit binary polynomial test. In particular, under these hypotheses, a failure at a cube-full index with $a\ge4$ forces the entire nontrivial part of the regular representation to occur.

The gain over [the earlier rank bound](odd-return.md#5-a-stronger-rank-bound-by-taking-tensor-powers) is structural. The missing dimensions cannot be spread over many unrelated characters. The argument uses the signs of **all products** in a putative relation space. Within an irreducible space, the local signs at each coefficient prime run through one orbit of equal weights. Small correlations force those orbits to fill almost the entire dual space.

![A seven-point orbit and the obstruction to splitting the nonzero forms into several orbits.](orbit-rank.svg)

## 1. Make all signs compatible

Use $K=L\mathbb Q(\alpha)$ and let $G$ act by fixing $\alpha$. With $z=(\beta/\alpha)^t$, each piece satisfies $D_i=\alpha^{tD_*} F_i(z)$ with $D_*=\varphi(m)/d$. Use subscripts $S$ for products. For $S\in\mathcal W$, $F_S(z)$ is square in $K$ by even cardinality.

Choose $Y_S^2=F_S(z)$ so that
$$
 Y_S Y_T=Y_{S+T}F_{S\cap T}(z),\qquad gY_S=Y_{gS}\quad(g\in G).
$$
For the first condition start with arbitrary individual square roots of the $F_i(z)$ in an algebraic closure and take products. Each product on $\mathcal W$ lies in $K$ since both of its possible values do. Write $Y_S^0$ for these choices. To obtain both conditions take
$$
 Y_S=\frac{\prod_{g\in G}g(Y^0_{g^{-1}S})}{F_S(z)^{(d-1)/2}} .
$$
Odd degree makes this a square root, and multiplication gives the first condition because $F_S F_T=F_{S+T}F_{S\cap T}^2$.

At each small place $v$ use the convergent branches $f_i=\sqrt{F_i}$ at zero with constant term one. Write
$$
 Y_S/f_S(z)=(-1)^{\lambda_v(S)}.
$$
The two conditions say that $\lambda_v$ is a binary linear form on $\mathcal W$ and $\lambda_{gv}=g\lambda_v$ with the dual action. Over each $\ell\mid Q$ the small places form one $G$-orbit, with equal individual weights of total
$$
 w_\ell=\frac{v_\ell(Q)\log\ell}{\log Q}.
$$
Thus on any invariant subspace $V\subseteq\mathcal W$ the resulting probability distribution $\mu$ on the dual $V^*$ is a sum of uniform orbit measures with these fixed weights.

For any nonzero $S\in V$, put
$$
 b_S=\sum_{\lambda\in V^*}\mu(\lambda)(-1)^{\lambda(S)}.
$$
This is the signed weight in the [uniform height argument](odd-return.md#4-uniform-height-estimate). Indeed $S$ is a nonempty proper subset since $d$ is odd. Taking the better sign gives surplus $|b_S|/2$. As the polynomial has degree at most $\varphi(m)$, the cited estimate gives
$$
 b_S^2\ll_{P,Q}\varphi(m)/t=o(1/d). \tag{1}
$$
There is nothing to show here for $b_S=0$.

## 2. The dual orbits must nearly fill the space

Let $N=|V|$. Orthogonality of binary characters and (1) give
$$
 N\sum_{\lambda}\mu(\lambda)^2=1+\sum_{S\ne0}b_S^2=1+o(N/d). \tag{2}
$$
The support has size at most $d\omega(Q)$ since there is at most one orbit for each prime of $Q$. By Cauchy–Schwarz the left side is at least $N/(d\omega(Q))$. Thus $N=O_Q(d)$, and the right side of (2) is $1+o(1)$.

First take $V$ irreducible of dimension $h$. Over $\mathbb F_2$, a generator acts as multiplication by some element of order $r>1$ in $\mathbb F_{2^h}^\times$. Indeed the representation is given by one irreducible factor of $X^d-1$, with the trivial factor absent from $I$. The dual action has the same order. Every nonzero dual orbit has size $r$, and their number is $c=(N-1)/r$.

We may assume $N\to\infty$. Otherwise along a bounded subsequence each nonzero $S$ has signed weight a sum over $\ell$ of $w_\ell$ times a nonzero rational with odd denominator at most $N$. This follows from averaging signs on an odd orbit. There are only finitely many choices and none sums to zero by unique factorization after clearing denominators, contradicting (1).

No coefficient prime can contribute to the zero form once $N$ is large, by (2) and the fixed positive weights. Put $W_1,\ldots,W_c$ for the total weights on the nonzero orbits, including zeros for empty ones. Equation (2) becomes
$$
 (N/r)\sum_{j=1}^c W_j^2=1+o(1).
$$
Since there are at most $\omega(Q)$ nonzero weights, $c$ is bounded. Hence $c\sum_j W_j^2=1+o(1)$. The left side takes only finitely many values, so equality holds eventually. Equality in Cauchy–Schwarz forces all $W_j$ equal. Two disjoint nonempty sets of coefficient primes cannot have equal weight by unique factorization. Therefore $c=1$.

Now $\mu$ is uniform on all nonzero forms, giving $b_S=-1/r$ for each nonzero $S$. This proves the claimed size constraint by (1). Also the decomposition group at each small place fixes its nonzero form, so acts trivially on $V^*$. This proves complete splitting in the degree-$r$ field. Finally $h$ cannot be even because $3\nmid d$ and $3\mid2^h-1$ for even $h$.

## 3. At most one exception

Since $d$ is odd, $X^d-1$ is squarefree over $\mathbb F_2$ and the regular module contains each irreducible exactly once. Suppose $\mathcal W$ contained two distinct irreducibles with orders $r_1,r_2$. By §2, both exceed $\sqrt d$ for large members. Take their direct sum for $V$ and put $r=\operatorname{lcm}(r_1,r_2)\mid d$.

The forms from each coefficient prime have both components nonzero by §2, so their orbits all have size $r$. The number of orbits having both components nonzero is $c=r_1r_2/r=\gcd(r_1,r_2)$. Now $N=(r_1+1)(r_2+1)$ and $N/r=(1+o(1))c$. Equation (2) and precisely the same finite weight argument force $c=1$. But then $r_1r_2=r\le d$, impossible. This proves the kernel claim.

## 4. Which characters must be unramified?

The map $S\mapsto[D_S]$ from $I$ into $L^\times/L^{\times2}$ is $G$-equivariant with kernel $\mathcal W$. Each irreducible outside the kernel maps injectively. Under $PQ$ even or $3\mid t$, [the dyadic and valuation proof](odd-return.md#2-how-many-square-classes) makes its image unramified at all finite places. Kummer theory and class field theory therefore embed this image equivariantly in the dual of the narrow class group modulo squares.

Even without those assumptions, use any divisor $b>1$ of $d$ for which $3$ or some prime $s>3$ of $k$ is a $b$th power modulo $q$. Every irreducible whose order divides $b$ is made up of subsets constant on the cosets of the subgroup of index $b$. The product over one such coset is precisely the corresponding piece of the degree-$b$ construction. Thus the same unramified conclusion holds on these components by [the alternative dyadic tests](odd-return.md). Unramifiedness persists on extension to $L$. Different choices of $b$ can be used simultaneously.

There is one more option for odd $P,Q$, $3\nmid t$. Let $w=w_0^t$ with $w_0$ as in [the quartic proof](quartic-return.md#4-the-dyadic-correction). The same degree-$b$ conclusion holds if $2$ is a $b$th power modulo $q$ and either

* $k$ is even and $w$ has order three, or
* $k$ is odd and $w$ has order six.

In the first case pair the divisors $e,2e$ in the reference product there. The cosets agree and inversion preserves the trace values, so the terms cancel. In the second case $G_I(-1)=G_{2I}(1)/G_I(1)=1$ for every coset. For odd $e$, $w^e$ has order six or two. At order six the identity $T_I(w^e)^2=G_{3I}(-1)/G_I(-1)=1$ gives the same value on every coset by conjugacy. At order two this is immediate from $G_I(-1)=1$. Thus the reference ratios are again squares.

In particular, taking the union of the covered orders $b>1$ (including all their divisors greater than one), the narrow 2-rank is at least the sum of $\varphi(b)$ over those orders, less the dimension of the possible exceptional constituent if its order was included. This counts characters without double counting overlaps.

## 5. An exact dyadic computation

For odd $P,Q$ and $3\nmid t$, one can compute the entire subspace on which the dyadic obstruction disappears. This can detect components beyond the splitting tests of §4. The following computation uses only a binary polynomial gcd.

Fix $u$ representing a generator of $G$ and put $j(x)=\log_u(\pm x)\bmod d$ for $x$ nonzero modulo $q$. Work over $\mathbb F_2$. Set
$$
 A(X)=1+X+\cdots+X^{d-1},\qquad
 B(X)=\sum_{\substack{1\le a\le d\\a\equiv1\bmod3}}X^{j(a)}.
$$
Let $\eta=1$ in the two cases listed for the extra test at two in §4, and $\eta=0$ otherwise. Put
$$
 D(X)=B(X)(1+X^{j(2)})^\eta
 \prod_{s\mid k,\ s\text{ prime},\ s>3}(1+X^{j(s)}).
$$
Every irreducible factor of $\gcd(A,D)$ contributes its representation to the dual narrow class group, except possibly the one kernel constituent already described. Thus the degree of the gcd, minus the dimension of that constituent if included, is a lower bound on the narrow 2-rank. For example, at $q=311$, $\gcd(A,B)$ has degree ten even though $j(3)$ generates the full group of order 155. This illustrates the dyadic test alone, without asserting a return or an asymptotic conclusion at this prime.

**Proof.** Write $\xi_a=\zeta_q^a+\zeta_q^{-a}$ and $\sigma_2$ for the automorphism acting by 2. For units $U$ at two define
$$
 \partial U=\frac{U^2/\sigma_2(U)-1}{2}\bmod 2.
$$
This is well-defined since $\sigma_2$ lifts Frobenius. It is additive on products. It vanishes exactly when $U$ is a unit square modulo four. Indeed $U\equiv V^2\bmod4$ implies $U^2\equiv V^4\equiv(\sigma_2 V)^2\equiv \sigma_2 U\bmod4$. Conversely apply $\sigma_2^{-1}$ to the last congruence $U^2\equiv\sigma_2 U$. Such a square modulo four gives an unramified or split quadratic algebra as in [the cyclic-field construction](aligned.md).

In the full real field the reference factor $T_{\{\pm a\}}(v)$ of [the quartic computation](quartic-return.md#4-the-dyadic-correction) is just $b-\xi_a$ for $b=v+v^{-1}$. Write $g_a=1/(1+\xi_a)$ modulo two. From $\sigma_2(\xi_a)=\xi_a^2-2$ one obtains
$$
 \partial(b-\xi_a)=
 \begin{cases}
 1 & b=\pm2,\\
 1+g_a & b=-1,\\
 1+g_a+g_{2a} & b=1 .
 \end{cases}
$$
All denominators are units since $q>3$. In the Möbius product over $e\mid k$ the signs of the exponents disappear, and constant terms disappear on even subsets. Terms with $3\mid e$ contribute only a constant. For $3\nmid e$ the trace is $-1$ for order three and $1$ for order six. Pairing $e,2e$ when $k$ is even leaves the multiplier $1+\sigma_2$ if $w$ has order three and 1 if $w$ has order six. Without a factor two in $k$ the two multipliers are interchanged. This gives exactly the exponent $\eta$ above. The scalar $Q^{tD_*/2}$ also cancels on even subsets.

The $d$ elements $\xi_a$ for $1\le a\le d$ are a binary basis of $\mathcal O_L/2$. A relation would give a polynomial of degree at most $q-1$ with zero constant term divisible by $\Phi_q$ modulo two, hence identically zero. In this basis
$$
 g_1=\sum_{1\le a\le d,\ a\equiv1\bmod3}\xi_a.
$$
Indeed $q\equiv-1\bmod3$, so the full set of exponents here is $1,4,\ldots,q-1$. Multiplying the sum by $1+\zeta_q+\zeta_q^{-1}$ gives the complete sum through exponent $q$ including exponent zero, equal to 1. We therefore identify $g_1$ with $B(X)$ in the regular binary module using $\xi_a\leftrightarrow X^{j(a)}$. Multiplication of labels by any prime $s>3$ contributes the operator $1+X^{j(s)}$ when including divisors with and without $s$. Thus the dyadic map on $I$ is multiplication by $D(X)$ modulo $X^d-1$. Since the latter polynomial is squarefree, its kernel on the augmentation space consists exactly of the components in $\gcd(A,D)$. Section 4 finishes the proof.

**Limit.** The kernel restriction needs no extra dyadic assumptions in the stated growth range. The gcd bound is valid even for the remaining odd coefficients but can be zero. There is no general upper bound here on the occurring representations.

**Finite checks.** Run `python3 -B audit_orbit_rank.py`. It checks binary character orthogonality and the signed averages on 16 orbit distributions and counts the orbits of 21 simultaneous rotations. For an order-five orbit in a four-dimensional binary dual the nontrivial signed averages are $-3/5$ five times and $1/5$ ten times. The same script verifies the dyadic formulas by exact arithmetic modulo four. The checks do not establish the height estimate or class field theory.

This is a proof draft without claims of priority or Lean verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof, exposition and checks.
