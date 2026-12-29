# A square would require many independent unramified quadratic extensions

**Proof draft for adversarial review.** Let $P,Q$ be coprime nonzero integers with the ratio of the roots of $X^2-PX+Q$ of infinite order. Set $U_0=0,U_1=1,U_{m+2}=PU_{m+1}-QU_m$. Call $n$ a failure if there is no prime outside $P^2-4Q$ first dividing the sequence at $n$ to odd order. Put
$$
 K_n=\mathbb Q(\zeta_n+\zeta_n^{-1}),\qquad
 H=4(P^2+4|Q|).
$$
The 2-rank of a finite abelian group $A$ means $\dim_{\mathbb F_2}(A/2A)$.

**Proposed theorem.** At a failure for **real roots**, the ordinary ideal class group of $K_n$ has 2-rank at least
$$
 c\,\log n\,\frac{\log\log n}{\log H} \tag{1}
$$
for an absolute $c>0$ and all sufficiently large $n$ depending effectively on $H$. The same conclusion holds for **complex roots with $Q\not\equiv2\pmod4$**, using the narrow class group. For the remaining complex family, §6 gives a related bound after removing one repeated prime. There is no condition on the number of prime divisors or their exponents.

For fixed coefficients this rules out all sufficiently large failures in any family with the indicated 2-rank $o(\log n\log\log n)$, including $O(\log n)$. The condition concerns the arithmetic of the field alone. We do not know this bound on the class groups in general. In particular the proof leaves [Granville's eventual assertion, §7](https://arxiv.org/abs/1212.6306) open. For real $Q\equiv2\pmod4$ the statement is vacuous by his Theorem 3. For odd $P,Q$ and real roots see also the [project's Lean theorem](../../lean/proof.md).

**Why should a square have this consequence?** At a failure the cyclotomic factor is a square apart from possible primes of the index. Ratios of many conjugate factors give quadratic extensions unramified at all finite primes. What prevents these extensions from coinciding? A square root of a short product would be an algebraic integer with every conjugate small. Such integers have short expressions as sums of roots of unity. We turn the supposed square into an identity in one formal variable. A simple root of that identity is impossible on the square side.

![Four different factors would form a square if a nonidentity involution were invisible to all the unramified classes.](class-growth.svg)

## 1. From failure to unramified classes

Take $n>12$, $Q\not\equiv2\pmod4$. Put $G=(\mathbb Z/n)^\times/\{\pm1\}$, $\xi_j=\zeta_n^j+\zeta_n^{-j}$ and
$$
 B_j=P^2-2Q-Q\xi_j.
$$
The norm of $B_1$ is $C_n=\Phi_n(\alpha,\beta)$ by pairing inverse roots. Choose a reference $R_j$ as follows.

| Condition | $R_j$ |
|---|---|
| $4\mid Q$ | $1$ |
| $P$ even | $\epsilon(2+\xi_j)$, where $\epsilon=\pm1$ is congruent to $-Q$ modulo four |
| $PQ$ odd | $-1+\epsilon\xi_j$, with the same choice of $\epsilon$ |

Thus $B_j\equiv R_j\bmod4$. At an odd prime $\ell$ dividing the norm of $B_1$, the reduced root ratio has order $n/\ell^{v_\ell(n)}\mid\ell\pm1$. Primes of $Q$ are excluded by the recurrence. The order follows by reduction of the cyclotomic polynomial and the divisibility by Frobenius. If $\ell\nmid n$ this gives first appearance outside the discriminant and no earlier cyclotomic factor contributes. An odd prime of $R_1$ requires the order of the reduced $\zeta_n$ to divide 2 or 6, by the formulas for $R_1$. It must divide $n$. For either $B_1$ or nonconstant $R_1$, vanishing determines the trace $\xi_1$ uniquely in $\mathbb F_\ell$, so exactly one place of residue degree one divides it, since $\mathcal O_{K_n}=\mathbb Z[\xi_1]$. Thus the norm parity passes to valuations. Compare the [order argument](comparison.md#1-isolate-first-appearances).

Consequently at failure any odd valuation at an odd prime of $B_1$ or $R_1$ must be above the largest prime $q$ of $n$. Indeed if $\ell\mid n$ all prime divisors of $n/\ell^{v_\ell(n)}$ are smaller than $\ell$ in the order test for $B_1$. The same holds for the order dividing 2 or 6 for $R_1$, including $\ell=3$. If such a valuation occurs, write $n=q^e h$. Then $h\le q+1$ since $q\ge3$, and for the reference at $q=3$ the cofactor divides 2. Restrict $j$ to the inertia group $J\subset G$ at $q$. It fixes each place above $q$ since the extension is abelian. This group has size at least $\varphi(q^e)/2$, by cyclotomic ramification. In the absence of such a valuation take $J=G$. In either case
$$
 |J|\ge \sqrt n/5.
$$
For the first case use $n\le2q^{2e}$ and $\varphi(q^e)\ge2q^e/3$, for the other use $\varphi(n)\ge\sqrt{n/2}$ by multiplication over prime powers. The ratios
$$
 w_j=\frac{B_j/R_j}{B_1/R_1},\qquad j\in J
$$
have even valuations at all odd primes.

**The prime two.** If $R_j$ is a dyadic unit at all dyadic places, $w_j\equiv1\bmod4$ there. Otherwise the odd part of $n$ is 1 when $P$ is even, and 3 when $PQ$ is odd, by the order of the reduced root of unity. In each case $K_n$ has a unique place over two with residue field $\mathbb F_2$ and each $R_j$ is a uniformizer.

* For $n=2^a$ this follows by total ramification and $2+\xi_j=(1+\zeta_n^j)(1+\zeta_n^{-j})$, of absolute real norm 2.
* For $n=3\cdot2^a$ the inertia group from the $2^a$ part maps onto the real Galois group, by the Chinese remainder theorem. In the full field the ramification index is the same. Up to units the reference has the form $(z^3-1)/(z-1)$ or $(z^3+1)/(z+1)$ for $z=\zeta_n^j$. The denominator is a dyadic unit and the numerator is a uniformizer since $z^3$ and $-z^3$ are primitive $2^a$th roots.

In these exceptional cases write $B_j/R_j=b+4d/R_j$ with $b,d$ rational integers independent of $j$ and $b$ odd, by matching the coefficient of $\xi_j$ exactly. The difference $1/R_j-1/R_1$ is integral because the uniformizers agree modulo the square of the maximal ideal, by the residue field calculation. Hence $B_j/R_j$ is a unit and $w_j\equiv1\bmod4$ here as well.

Thus $K_n(\sqrt{w_j})/K_n$ is unramified at every finite place, using $T^2-T-(w_j-1)/4$ at two. For real roots all $B_j$ are positive and the even-$PQ$ references have constant sign, so every real place splits. In the real odd-coefficient family we already have the complete [Lean theorem](../../lean/proof.md) and do not use the sign conclusion there. By ordinary or narrow class field theory respectively, the dimension of the span of the square classes $[w_j]$ is bounded above by the corresponding class group 2-rank. Indeed quadratic square classes give distinct characters by Kummer theory and all the characters here factor through the indicated class group.

## 2. Short expressions in a cyclotomic field

Here is a self-contained crude form of the bounded-house principle for cyclotomic integers, in the spirit of Cassels and Loxton. We allow rational coefficients. For a cyclotomic integer $x\in\mathbb Q(\zeta_n)$, let $M(x)$ denote the mean of $|\sigma x|^2$ over its conjugates. It is at least one if $x\ne0$ by the absolute norm. We claim that $x$ is a rational linear combination of at most
$$
 C M(x)^4,\qquad C=401!
$$
powers of $\zeta_n$.

If $p^2\mid n$, write $x=\sum_{i=0}^{p-1}\zeta_n^i x_i$ with integral coefficients in $\mathbb Q(\zeta_{n/p})$. Orthogonality of the $p$ lifts gives $M(x)=\sum M(x_i)$, so induction applies. When $n$ is squarefree and has no prime greater than 400, use the power basis. Otherwise take $p>400$ dividing squarefree $n$ and write $x=\sum_{i=0}^{p-1}\zeta_p^i x_i$ over $\mathbb Q(\zeta_{n/p})$ with integral coefficients. Both decompositions follow from $\mathcal O_{\mathbb Q(\zeta_n)}=\mathbb Z[\zeta_n]$. In this second decomposition we may subtract any $x_j$ from every coefficient.

Regard the coefficient vectors in their Euclidean space of conjugates, with squared norm $M$. Let $v_i$ be these vectors minus their mean and scale all vectors so $\sum_i\|v_i\|^2=1$, assuming $x\ne0$. Averaging over the $p-1$ primitive roots gives the scaled energy $p/(p-1)$ for $x$. We show there is $j$ with
$$
 \sum_i\|v_i-v_j\|^8\le (p/(p-1))^4. \tag{2}
$$
Scaling back gives $\sum_i M(x_i-x_j)^4\le M(x)^4$, as needed for induction.

* If every squared length is at most $0.6$, choose a shortest vector $v_j$. Then $\sum_i\|v_i-v_j\|^2\le2$ and each squared distance is at most $(\sqrt{0.6}+1/\sqrt p)^2<0.69$. Hence the left side is at most $2(0.69)^3<1$.
* Otherwise translate by the mean of the $p-1$ vectors other than the outlier. Call the outlier $y$ and the rest $s_i$, with $\sum s_i=0$. Write $T=\sum\|s_i\|^2$, $A=\|y\|^2$. Then $0\le T<0.4$, $0.6<A<1.01$, and $p/(p-1)=A+pT/(p-1)$. For $T\le16/p$ choose $s_j$ nearest $y$. The squared distance is at most $A+T/(p-1)$ by averaging. The other eighth powers sum to at most $16pT^4\le0.41T$ since each squared distance is at most $2T$. The fourth power gap available is at least $4A^3T>0.86T$ for $T>0$, and the zero case gives equality.
* When $T>16/p$ choose a shortest $s_j$. Its squared distance from $y$ is at most $A+2\sqrt{AT/(p-1)}+T/(p-1)<A+0.55T$. The other squared distances have sum at most $2T$ and maximum at most $1.11T$. Their eighth powers sum to at most $2T(1.11T)^3<0.18T$, while the available gap exceeds $4(0.6)^3(0.45)T>0.38T$.

This proves (2).

## 3. Lifting a short square relation

Put $D_j=B_j R_j$. The reference is either 1 or a Laurent polynomial in $\zeta_n^j$ all of whose zeros are roots of unity. The two zeros of $P^2-2Q-Q(Z+Z^{-1})$ are $\gamma=\alpha/\beta$ and $\gamma^{-1}$, distinct and nontorsion. For a nonempty set $I\subset G$ of $l$ distinct classes we claim
$$
 \prod_{j\in I}D_j\ \text{square in }\mathbb Q(\zeta_n)
 \quad\Longrightarrow\quad
 n\le S!\,(2l+2)^{R+l},\qquad
 R=C H^{4l},\quad S=R^2+5^l. \tag{3}
$$

A putative square root is integral with mean squared size at most $H^l$, so it has at most $R$ terms by §2. Expand its square minus the product as a rational vanishing sum of at most $S$ roots of unity. Each $D_j$ has at most five Laurent terms of exponents between $-2$ and 2. Discard zero coefficients and retain the source monomial of each term even if evaluated roots coincide. Partition the sum into minimal vanishing subsums.

In each subsum every ratio of roots has order dividing $S!$, by the elementary vanishing-sum argument of Mann. For completeness, divide by one term's root and take $m$ the least common multiple of the resulting orders. If $p^2\mid m$, grouping the terms by their exponents of $\zeta_m$ modulo $p$ gives separate vanishing by linear independence over $\mathbb Q(\zeta_{m/p})$. Minimality leaves just one group, contradicting the definition of $m$. If $p$ divides $m$ once, group by powers of $\zeta_p$ over $\mathbb Q(\zeta_{m/p})$. The $p$ coefficients are all equal by the minimal polynomial. They cannot all vanish by the same minimality argument. Thus each such $p$ is at most the length, proving the assertion.

Use separate formal coordinates for the $l$ roots $\zeta_n^j$ and for each root used in the square root expression. Each term has an exponent vector in at most $R+l$ coordinates. Let $V$ be the rational span of differences of these vectors within the respective subsums. The differences have Euclidean length at most $2l+2$ when one term is from each side, at most $4\sqrt l\le2l+2$ for two product terms, and at most 4 for two square terms.

If a coordinate vector of one of the first $l$ roots lies in $V$, solve for it using independent difference rows. Clearing a nonzero minor gives a positive multiple $b$ of that coordinate vector in their integer span, with $b\le(2l+2)^{R+l}$ by Hadamard. Evaluating the original roots of unity, the corresponding $b$th power has order dividing $S!$. But the original root has order $n$, proving (3).

Otherwise choose an integer vector perpendicular to $V$ with its first $l$ coordinates all nonzero. This is possible by avoiding finitely many proper hyperplanes over the rationals. For each coordinate replace its original root $z_i$ by $z_i X^{m_i}$, with $m_i$ the chosen integer coordinate. The Laurent identity survives because each subsum acquires a common monomial. The square side is still a square. On the product side every $B_j$ now contributes a simple nonzero root solving
$$
 \zeta_n^j X^{m_j}=\gamma.
$$
Such a root cannot occur in a reference, since that would make $X$ torsion. If also $\zeta_n^k X^{m_k}=\gamma^{\pm1}$, then $\gamma^{m_k\mp m_j}$ is torsion, so $m_k=\pm m_j$ with the corresponding sign. Hence $k\equiv\pm j\pmod n$, excluded by construction. This simple zero contradicts the square identity.

## 4. Counting many square classes

For two distinct subsets of $J$ of the same size $t$, equality of the products of the classes $[w_j]$ would imply that the product of $D_j$ over the nonempty symmetric difference is a square. The common denominator cancels and $B_j/R_j$ and $B_jR_j$ have identical square class. By (3) these $\binom{|J|}{t}$ classes are distinct whenever $n$ exceeds the bound in (3) with $l=2t$.

For instance take $t=\lfloor\log\log n/(64\log H)\rfloor$. Then $R\le C(\log n)^{1/8}$ and $S=O_C((\log n)^{1/4})$ at $l=2t$. The logarithm of the bound in (3) is $o(\log n)$ with effective constants, using $S!\le S^S$. For sufficiently large $n$ the required rank is therefore at least
$$
 \log_2\binom{|J|}{t}\ \ge\ t\log_2(|J|/t)\ \gg\ \frac{\log n\log\log n}{\log H}.
$$
This proves (1). The numerical threshold from this proof is extremely large. The useful point is the growth required of the rank along a hypothetical infinite exceptional family.

## 5. Faithful action can force a much larger rank

For sufficiently large $n$ the action of $J$ on the span of the classes $[w_j]$ is **faithful**. Indeed $u[w_j]=[w_{uj}]+[w_u]$ in additive notation. If $u\ne1$ acts trivially then $[w_{u^2}]=0$, forcing $u^2=1$ by (3) at length two. Take $j\notin\{1,u\}$. Now $[w_{uj}]+[w_u]+[w_j]=0$ would give a square product of the four distinct factors $D_{uj},D_u,D_j,D_1$, contrary to (3).

Consequently if $J$ contains an element of odd prime power order $s$, the rank is at least $\operatorname{ord}_s(2)$. Indeed a binary matrix of order $s$ has an eigenvalue of exact order $s$ since the polynomial $X^s-1$ is separable and the divisors of $s$ form a chain. The degree of that eigenvalue over the binary field is $\operatorname{ord}_s(2)$. An element of order $2^b$ with $b\ge1$ instead requires rank greater than $2^{b-1}$ by the unipotent Jordan block bound.

In particular, at $n=p^a$ for an odd prime $p$ and $a\ge2$ the action is faithful on the full real Galois group, since $p$ is totally ramified. The necessary rank is at least $\operatorname{ord}_{p^{a-1}}(2)$. For $p=3$ this equals the whole degree $3^{a-1}$ times $2/3$, by lifting the exponent in $4^{3^j}-1$. For general mixed indices in the real-root case, the [return argument](return-rank.md) excludes every possible old prime of $B_1$ whenever $n$ has two distinct odd prime factors or $4\mid n$ and $n$ has an odd factor. The even-$PQ$ references then have no odd exceptional place either. Thus in this case too one may take $J=G$, and apply the action bounds at **every** prime in the conductor.

## 6. Repeated primes in the remaining complex family

Suppose $Q\equiv2\pmod4$ and $p^2\mid n$ for some prime $p$, possibly 2. Pass to the sequence with coefficients $P'=\alpha^p+\beta^p$ and $Q'=Q^p$. They are coprime since $P'\equiv P^p$ at every prime of $Q$. The root ratio stays nontorsion and now $4\mid Q'$. A witness at $m=n/p$ transfers to a witness at $n$. Indeed $U_{mp}=U_p U'_m$ and the new discriminant is $(P^2-4Q)U_p^2$. The witness prime avoids $U_p$ and the original discriminant, so the original valuation agrees and the original order $h$ satisfies $h/\gcd(h,p)=m$. As $p\mid m$, this forces $h=n$. This is the [sampling argument](../../lean/FirstPrimes/Stride.lean).

Consequently at a failure, for any fixed repeated prime $p$ the **narrow** 2-rank at $K_{n/p}$ must be $\gg_{P,Q,p}\log n\log\log n$ for sufficiently large $n$. Even varying $p$ the proof gives
$$
 \operatorname{rank}_2\operatorname{Cl}^+(K_{n/p})
 \gg \frac{\log n\log\log n}{p\log H}
 \qquad\left(p\le\frac{\log\log n}{256\log H}\right)
$$
for all sufficiently large $n$. Indeed $H'=4((P')^2+4|Q'|)\le H^{2p}$ by $|\alpha|=|\beta|=\sqrt Q$. The chosen subset length in §4 is at least one in this range, so taking the integer part costs at most a factor of two. The remaining threshold estimates in §4 are uniform in $H'$.

## Checks

Run `python3 -B audit_class_growth.py` with Python 3.10+ and SymPy. The [audit](audit_class_growth.py) tested (2) with integer arithmetic on 720 vector lists, including near-equality cases. It checked the two exceptional dyadic calculations in 62,244 examples by reducing the constant and linear terms in the trace after dividing the cross difference by four. Finally it excluded squares for 50,072 individual products of one to three conjugates in 152 sequence and conductor choices. It evaluated at primes splitting completely in the full cyclotomic field and found a nonsquare reduction for each product. This provides finite examples independently of the very large sufficient threshold in (3). These checks do not prove the general theorems.

The argument uses standard facts on cyclotomic integer rings and ramification, quadratic Kummer theory and the class field interpretation of ordinary and narrow class groups, as in Washington, *Introduction to Cyclotomic Fields*, and Neukirch, *Algebraic Number Theory*. For context on the methods in §§2–3 see J. W. S. Cassels, *On a conjecture of R. M. Robinson about sums of roots of unity*, J. H. Loxton, *On the maximum modulus of cyclotomic integers*, and H. B. Mann, *On linear relations between roots of unity*. The elementary bounds used here are proved above. This draft makes no priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks. The new proof is on paper and requires independent review.
