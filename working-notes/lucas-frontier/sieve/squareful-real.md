# All sufficiently large squareful indices with real roots

**Proof draft for independent review.** Fix coprime nonzero integers $P,Q$ with $P^2>4Q$. Write $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. For $m=\operatorname{rad}(n)$ and $t=n/m$, we propose that **every sufficiently large** $n$ with
$$
                         t\ge\varphi(m)
$$
has a prime outside $P^2-4Q$ first dividing $U$ there and occurring to odd order. The threshold can depend on $P,Q$. This includes all sufficiently large squareful numbers, in particular $p^2$ and $2p^2$ for all sufficiently large primes $p$.

[The large repeated part estimate](balanced-pade.md) required $t\ge C(P,Q)\varphi(m)$ with an unspecified large constant. [The two-ended argument](reciprocal.md) reached constant one with a restriction on the divisors of the coefficients. Here we remove that restriction, using [polarization](polarization.md) to produce square products and **Frobenius at each prime dividing $Q$ to align their signs**. This step costs only boundedly many binary equations even if the number of places above those primes grows. We choose a product using about half the factors. This nearly halves the polynomial degree in the height comparison.

![A middle-third row at 23 and the sign differences](frobenius-signs.svg)

## 1. The square products

Take $P>0$ by alternating signs. Write $a>|b|$ for the roots, $K_0=\mathbb Q(a)$ and $W=\log_2 a>0$. Argue by contradiction along an unbounded family of failures. The largest prime $q$ of $m$ tends to infinity by [fixed-support finiteness](free-prime.md). Write $k=m/q$, $d=(q-1)/2$, $L=\mathbb Q(\zeta_q)^+$, $G=\mathbb F_q^\times/\{\pm1\}$ and $K=K_0 L$. For large $q$ the intersection of the two fields is rational by ramification, so $G$ acts fixing $K_0$.

When $P,Q$ are both odd use [the formalized theorem](../../lean/proof.md). When $Q\equiv2\bmod4$ use [Granville, Theorem 3](https://arxiv.org/abs/1212.6306). If $|Q|=1$ the [reciprocal bound](reciprocal.md#6-real-quadratic-roots) already suffices since the gap is $1/2$ and $W\ge\log_2((1+\sqrt5)/2)>1/4$. Hence assume $PQ$ even and $|Q|\ge3$.

Put $z=(b/a)^t$ and $D_0=2\varphi(k)$. For $i\in G$ define
$$
 F_i(X)=\prod_{j\in\{i,-i\}}\prod_{\xi\ \mathrm{primitive}\ k\mathrm{th}}
       (1-\zeta_q^j\xi X),\qquad D_i=a^{tD_0}F_i(z).
$$
For $k=1$ take $\xi=1$. Each $F_i$ is reciprocal, in $\mathcal O_L[X]$ and of degree $D_0$. The $D_i$ lie in $L$ by symmetry in $a^t,b^t$ and are totally positive by inverse pairing. Their product is $\Phi_n(a,b)$.

As in [the coset argument, §2](aligned.md#2-the-square-classes-of-the-pieces), every $D_i/D_j$ has even valuations at all finite primes. Indeed outside $q$ only one piece can vanish at a given prime since the $q$-components of the reduced roots are disjoint. An odd valuation of $\Phi_n(a,b)$ away from index primes would produce a witness. No smaller index prime $r$ can occur since the reduced order would be a multiple of $q$ dividing $r\pm1$, impossible for large $q$. At $q$ all pieces have equal valuations by total ramification and conjugacy.

At dyadic places the ratios are squares modulo four. For even $Q$ exactly one of $a,b$ is a unit locally and the reductions of the $D_i$ agree since $t\ge2$. For even $P$ with $Q$ odd, $z\equiv1\bmod2$, so $z+z^{-1}\equiv2\bmod4$ and $D_i\equiv Q^{tD_0/2}F_i(1)\bmod4$ by reciprocity. Each $F_i(1)$ is a dyadic unit and $F_i(1)/F_j(1)$ is a square as in [the odd-degree argument, §2](odd-return.md#2-how-many-square-classes). In the Möbius product
$$
 F_i(1)=\prod_{e\mid k}\big((1-\zeta_q^{ei})(1-\zeta_q^{-ei})\big)^{\mu(k/e)}
$$
the ratio at each $e$ is the square of a real sine unit by using an odd lift of $i/j$. Thus adjoining any ratio's square root is unramified at finite places and split at all real places. Its class gives a character on $C=\operatorname{Cl}(L)/2\operatorname{Cl}(L)$, equivariantly for the dual action by class field theory.

Identify binary subsets of $G$ with $A=\mathbb F_2[G]$. Let $I$ be the even subsets. Use $D_S,F_S$ for products indexed by $S$ and put
$$
 \mathcal W=\{S\in I:D_S\text{ is a square in }L\}.
$$
Write $R=\sum_{h\in G}s_h(u)h$, where $u=1+\zeta_q+\zeta_q^{-1}$ and $s_h(u)$ is 1 when $h(u)<0$, zero otherwise. For a generator $g$ of $G$ apply [polarization, §1](polarization.md#1-the-statement) to the difference of the sign bits at $1,g$. Its row is $(1+g)R^*$, where star inverts group elements. This annihilates $C$. Passing to the dual, $(1+g^{-1})R$ annihilates the ratio classes. Since $1+g^{-1}$ acts invertibly on the dual by [§3 there](polarization.md#3-separating-the-two-inputs), $R$ itself annihilates them. In particular
$$
                              RI\subseteq\mathcal W.                 \tag{1}
$$
This applies also when $d$ is even.

## 2. A space where the finite signs agree

Write $h_\ell\in G$ for the residue class of each prime $\ell\mid Q$. Set
$$
              V=\prod_{\ell\mid Q}(1+h_\ell)\,RI\subseteq\mathcal W.
$$
**The dimension of $V$ tends to infinity.** Take a fixed prime $r\nmid Q$ and use $1+h_r$ in place of $I$. The coefficients of $R$ are the middle-third bit $F(x)=[1/3<\{x\}<2/3]$ evaluated at $x=j/q$. Thus the resulting row, evaluated at $Bj$ with $B=r\operatorname{rad}(|Q|)$, is
$$
                          \sum_{e\mid B} F(ej/q).
$$
Its dilates by $1,\ldots,M$ are independent for each fixed $M$ once $q$ is large. In any nonempty sum take its largest multiplier $i$. At $x=1/(3iB)$ only the term $F(iBx)$ starts. On an interval immediately to the right the sum equals one. For fixed $M,B$ every such interval contains some $j/q$ eventually. This proves the assertion.

For $S\in\mathcal W$ choose $Y_S^2=F_S(z)$ in $K$, possible since $D_S$ is square and $D_0$ is even. Make the choices compatible by taking individual square roots of $F_i(z)$ in an algebraic closure and multiplying on each subset. This ensures
$$
                 Y_S Y_T=Y_{S+T} F_{S\cap T}(z).
$$
Each product lies in $K$ since both of its possible values do.

At small places $|z|_v<1$ take the local sign of $Y_S$ relative to the series $f_S=\prod_{i\in S}\sqrt{F_i}$ with constant term one, evaluated at $z$. At large places take the sign of $Y_S/z^{D_0|S|/2}$ relative to $f_S(1/z)$. All series converge for large $t$, by the roots on the unit circle and the denominator bound $4^j[X^j]f_S$ integral. The finite small or large places are exactly over $\ell\mid Q$ on the applicable side since the root ideals are coprime. The signs are multiplicative on subsets at both ends by the displayed identity and reciprocity. Write $\lambda_v(S)$ for their additive bits.

At a place over $\ell\mid Q$, $h_\ell$ fixes $v$ since the completion of $K_0$ there is $\mathbb Q_\ell$ (the two roots reduce to distinct roots $0,P$). The series at either end are carried to their $h_\ell$ translates by this automorphism. Hence for $T\in\mathcal W$
$$
       (-1)^{\lambda_v((1+h_\ell)T)}
             =Y_{h_\ell T}/h_\ell(Y_T)\in\{1,-1\}.                \tag{2}
$$
This quantity is independent of $v$ over $\ell$, including across both ends. In particular we need no equivariant choice of square roots. Because $V\subseteq(1+h_\ell)\mathcal W$, the subspace $V_0\subseteq V$ where **all** finite signs are positive has codimension at most $\omega(|Q|)$, the number of distinct prime factors of $|Q|$.

## 3. Getting the degree and signs at once

For a uniform $S\in V$, $|S|/d$ tends to $1/2$ in probability. Indeed the $d$ coordinate forms on $V$ are a transitive orbit of nonzero forms since $V$ is translation stable and nonzero. There are at least $\dim V$ distinct ones since they span $V^*$. They have equal multiplicity, and distinct forms give independent bits. Thus $\operatorname{Var}(|S|/d)\le1/(4\dim V)$. The same convergence in probability holds conditional on $S\in V_0$ by the bounded codimension.

Use the height weights in [the reciprocal bound](reciprocal.md), normalized so the small and large lists each have total weight one. Their unnormalized total per list is $H=h_2(z)=tW$. Write
$$
                      B_Q=\log_2|Q|,\qquad \rho=B_Q/(2W).
$$
The combined finite weight is $2\rho$ since in total the two root ideals have norm contribution $\log_2|Q|$ after normalization by the field degree. This works for integral and quadratic roots alike. At each infinite place the expected sign on $V_0$ is nonnegative because it is a binary character. Hence the expected total weight of matches to the positive branches on the two lists is at least $2\rho+(2-2\rho)/2=1+\rho$.

The match weight is bounded by two. We may therefore choose $S\in V_0$ with
$$
                 |S|/d=1/2+o(1),\qquad
                 \text{match weight}\ge1+\rho-o(1).
$$
Indeed discarding sets of relative size deviating by more than $(\dim V)^{-1/4}$ costs probability $o(1)$. Put $D=D_0|S|=(1/2+o(1))\varphi(m)$.

## 4. A height comparison for the selected product

The [reciprocal argument, §§2–4](reciprocal.md#2-two-symmetric-approximations) gives
$$
                    \limsup H/D\le
                  \frac1{4(1-\sqrt{1-\rho^2})}.                 \tag{3}
$$
We spell out the changes because the coefficients of $F_S$ now lie in a growing field, and the sign information concerns a chosen square root.

The linear coefficient is $-\mu(k)\sum_{i\in S}(\zeta_q^i+\zeta_q^{-i})$, a unit at some dyadic place. Otherwise reducing all conjugates at one prime would give a polynomial over $\mathbb F_2$ of degree at most $q-1$, zero constant term and nonempty support vanishing on all primitive $q$th roots, impossible. In the symmetric variable $X/(1+X)^2$ the linear coefficient changes by an even integer. Thus the [exact determinant proof](normal.md#1-the-determinant) applies at this place with valuation normalized by $v(2)=1$. Indeed its odd factors need only be local units and the auxiliary series before taking the square root has integral coefficients locally. We can take both signs positive in the reciprocal argument and both correction exponents zero since $4\mid D$.

For the analytic bound we need only the **average** over complex embeddings $\sigma$ of $\log_2\|\sigma F_S\|_\infty$ on the closed unit disk. It is $o(D)$. To see this set $T=\{\pm i:i\in S\}$ and consider
$$
                   G_h(X)=\prod_{i\in T}(1-\zeta_q^{hi}X)
$$
for $h$ uniform among nonzero residues. For $q\nmid j$, additive orthogonality followed by Cauchy–Schwarz gives
$$
    \mathbb E_h\left|\sum_{i\in T}\zeta_q^{hij}\right|
       \le\sqrt{q|T|/(q-1)}.
$$
For $q\mid j$ use $|T|\le q$. Expand $\log G_h$ on $|X|=1-1/q$, bound term by term in absolute value and average. The first estimate costs $O(\sqrt q\log q)$ and multiples of $q$ cost $O(1)$ by geometric damping. Passing to radius one multiplies the supremum norm by at most $(1-1/q)^{-q}$ by reversal and the maximum modulus principle. Each conjugate of $F_S$ is a product of $\varphi(k)$ rotations of a $G_h$, so the average logarithmic cost is $O(\varphi(k)\sqrt q\log q)=o(D)$.

In particular the symmetric Padé construction at grades $2A,2B$, $A-B=D/4$, $A+B=O(D)$ still has integral coefficients after multiplying maximal minors by $4^{AB+A}$. This uses the same series denominator estimate in $\mathcal O_K$. At each embedding the coefficient bound in bits is at most
$$
  2AB+O(D\log D)+O(D)\log_2\|\sigma F_S\|_\infty.
$$
Thus the average bound is $2AB+o(D^2)$. At least one of the pair and its adjacent pair is nonzero on $(z,Y_S)$ by the nonzero monomial determinant. The product formula at this pair gains Taylor order $A'+B'+1$ at matching places at both ends and costs growth $2A'$ at the large end, where $(A',B')$ is $(A,B)$ or $(A-1,B-1)$. The finite Taylor denominators cost $O(D)$ bits and the archimedean bound just proved suffices after division by $[K:\mathbb Q]$. Thus for any fixed $0<\eta<\rho/2$, putting $J=2(A+B)$,
$$
 H(J\eta-D/4)\le2AB+o(D^2)
      =(J^2-D^2/4)/8+o(D^2).
$$
Indeed $(A'+B'+1)(1+2\eta)-2A'\ge J\eta-D/4$. Take $J/D\to(1+\sqrt{1-4\eta^2})/(4\eta)$ and let $\eta\uparrow\rho/2$ to obtain (3). Here $0<\rho<1$ since $|Q|=a|b|<a^2$.

## 5. Why there is no gap between the tests

Since $H=tW$ and $D=(1/2+o(1))\varphi(m)$, (3) requires
$$
                         8W(1-\sqrt{1-\rho^2})\le1 .
$$
But $1-\sqrt{1-\rho^2}>\rho^2/2$. Thus $W>B_Q^2$. In this range $\rho<1/2$, so the [original two-ended bound](reciprocal.md#7-any-number-of-prime-factors) for the entire cyclotomic polynomial applies with average gap at least $1/2-\rho$. Integral roots are now impossible since they imply $a\le |Q|$. In $K_0$ each list has a single real place and finite fraction $\rho$, so any subset or its complement has weight at most $\rho$. Consequently failure requires
$$
                 1\ge4W(1-\sqrt{1-(1-B_Q/W)^2})
                       >2(W-B_Q)^2/W.
$$
For $|Q|\ge4$ the last expression exceeds $2(B_Q-1)^2\ge2$, impossible. For $|Q|=3$, $P$ is positive even and prime to three. If $P\le4$ then $a\le2+\sqrt7<5$ so $W<5/2<B_Q^2$ (use $3^{12}>2^{19}$). If $P\ge8$ then $a\ge4+\sqrt{13}>2^{29/10}$, hence $W>29/10$ and $B_Q<8/5$. Now $2(W-B_Q)^2/W>2(29/10-8/5)^2/(29/10)>1$. This finishes the contradiction.

**Scope.** The method covers a growing number of primes and arbitrary exponents subject to $t\ge\varphi(m)$. At a growing squarefree index $t=1$, so the argument leaves that case open. The finite-sign argument also works with complex roots once a suitable space of square relations is available. Total positivity in §1 is specific to the real case.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the research and proofs. This paper argument relies on the linked drafts and has not been formalized end to end.

## 6. How far below one can the constant go?

With $PQ$ even and $|Q|\ge3$, the split-product proof in §§1–4 actually works for every fixed
$$
              c>\frac{1}{8W(1-\sqrt{1-\rho^2})},\qquad t\ge c\varphi(m).
$$
Here $\rho=\log_2|Q|/(2W)$, $W=\log_2 a$. Indeed $\liminf H/D\ge 2cW$, so (3) alone gives a contradiction. The bound may be combined with the unsplit test, and the threshold in $n$ may depend on $c$.

For example $P=2,Q=-15$ gives $a=5,b=-3$. Then $W>9/4$ and $\rho>5/6$ by $5^4>2^9$ and $15^3>5^5$. Since $1-\sqrt{11}/6>4/9$, one may use $c=1/8$. Thus $15p^2$ works for every sufficiently large prime $p$, even though 3 and 5 appear just once. In fact for this sequence the same holds for all $Mp^2$ with $\varphi(\operatorname{rad} M)\le8 M/\operatorname{rad} M$ and $p\nmid M$, once the index is sufficiently large. The factors of $M$ can vary.

Run **python3 audit_frobenius_signs.py** for the binary calculations and **python3 audit_reciprocal.py** for the adjacent approximations. These checks do not establish the arithmetic inputs.
