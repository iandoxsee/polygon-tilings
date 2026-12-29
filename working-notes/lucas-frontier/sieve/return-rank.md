# When the old prime itself forces a new one

**Proof draft for independent review.** Let $P,Q$ be coprime nonzero integers with $P^2>4Q$. Use $U_0=0,U_1=1,U_{j+2}=P U_{j+1}-Q U_j$, and let $V_j$ be the sum of the $j$th powers of the roots. A witness first divides $U$ at the specified positive index, avoids $\Delta=P^2-4Q$ and has odd valuation there.

**Return theorem.** For every odd prime $q\nmid P Q\Delta$ let $H$ be its first positive index of divisibility. Then **every**
$$
 n=Hq^e,\qquad e\ge1,\qquad n\ge13
$$
has a witness. No bound on the number or multiplicities of primes in $H$ is needed. The same proof includes 12 when $PQ$ is even. Fibonacci at 12 shows why a qualification is needed.

For example, for $(P,Q)=(2,-1)$ the prime 5 first divides $U_3$. At 15 the cyclotomic factor is $1345=5\cdot269$. The same conclusion about a new prime applies at $75,375,\ldots$.

![The old prime 5 supplies an independent sequence of indices.](return-rank.svg)

**What this removes.** At a real-root index with at least two distinct odd prime factors, a failure would require the homogeneous cyclotomic factor $C_n=\Phi_n(\alpha,\beta)$ to be an actual square. The same holds when $4\mid n$ and $n$ has an odd factor, for $n\ge13$. This eliminates the alternative of an index prime times a square. It still leaves the square itself to exclude.

## 1. Locate the old factor

Change the sign of $P$ if necessary. The ratio $\gamma=\alpha/\beta$ is nontorsion. Its reduction has order $H>2$ dividing $q-1$ or $q+1$, by Frobenius. Hence $q$ exceeds every prime of $H$, including when $q=3$. The valuation of $C_{Hq^e}$ at $q$ is **exactly one**. In the unramified field of the roots at $q$, raising $\gamma^{Hq^{e-1}}$ to $q$ increases the valuation of its difference from one by exactly one by binomial expansion. Among the factors of $U_{Hq^e}/U_{Hq^{e-1}}$ only $C_{Hq^e}$ can contain $q$, by the order.

In detail, at any prime $\ell\mid C_n$ we have $\ell\nmid Q$ and the reduced ratio has order $n/\ell^{v_\ell(n)}$, by reducing the cyclotomic polynomial. This order divides $\ell\pm1$. A smaller odd prime of the index is impossible since the order would be a multiple of $q$. Two is impossible when $PQ$ is even since the reduced roots then either include zero or coincide and the odd part of $n$ exceeds one. For odd coefficients the only possible issue at two here has odd part 3, hence $q=3,H=4,e=1$. For $\ell\nmid n$ the order is $n$, so $\ell$ is primitive outside $\Delta$ and its valuation in $U_n$ equals its valuation in $C_n$. See the [order calculation](comparison.md#1-isolate-first-appearances).

All the factors with index greater than two are positive for real roots, by pairing nonreal conjugates in the defining product. A failure at a return therefore gives
$$
 C_n=q y^2. \tag{1}
$$
For the stated consequence at other mixed indices, an odd index prime in $C_n$ would likewise have rank $n/q^{v_q(n)}>2$ and so would give this return. In the odd-coefficient family use the existing theorem below directly, which also deals with two.

## 2. A quotient that can be tested at both moduli

For $P,Q$ odd use the project's [Lean theorem](../../lean/proof.md). For $Q\equiv2\pmod4$ use [Granville, Theorem 3](https://arxiv.org/abs/1212.6306), with $b=P,c=-Q$. Both results cover all the required indices. We prove the remaining case **$P$ even or $4\mid Q$**. The idea is to use Granville's formulas on several sampled sequences. The symbol at the old prime sees one nonsquare, while the symbols in the full factor occur in cancelling pairs.

Put $m=n/q$ and $T_r(m)=U_{mr}/U_m$, the $r$th Lucas term with coefficients $V_m,Q^m$. Choose any positive odd $r$ nonsquare modulo $q$. At $q$ the sampled roots coincide at the nonzero element $U_{m+1}$. Equivalently $V_m\equiv2U_{m+1}$ and $Q^m\equiv U_{m+1}^2$ by Cassini. Thus by the recurrence
$$
 T_r(m)\equiv r U_{m+1}^{r-1}\pmod q,
 \qquad \left(\frac{T_r(m)}q\right)=-1. \tag{2}
$$
Cancelling $U_m$ modulo $q$ would be invalid.

We show instead that
$$
 \left(\frac{T_r(m)}{C_n}\right)=1. \tag{3}
$$
All symbols with composite denominators are Jacobi symbols. Write
$$
 C_n=\prod_{a\mid\operatorname{rad}H} T_q(m/a)^{\mu(a)}.
$$
Indeed $T_q(m/a)$ is the product of $C_{q^e d}$ over $d\mid H/a$. Fix $a$ in this product and put $d=m/a$. Then $T_r(m)T_a(d)=T_{ar}(d)$. At the positive odd modulus $T_q(d)$ use [Granville, Corollaries 6.3 and 6.4](https://arxiv.org/abs/1212.6306) on the sequence with $b=V_d,c=-Q^d$. Its discriminant is $\Delta U_d^2>0$, $V_d>0$, and every prime of $Q$ avoids $V_d$ since $V_d\equiv P^d$ at those primes.

At subscripts $a,ar$ coprime to $q$ the symbols are nonzero. Their quotient is
$$
 \left(\frac rq\right)^{\kappa_d},\qquad
 \kappa_d=[P\text{ even and } Q^d\equiv1\pmod4].
$$
In fact the two subscripts have identical parity, even when $2\mid a$. Factors in the corollaries depending on the parity of the subscript cancel. For odd $V_d$ and $4\mid Q$ this leaves one. For even $V_d$ the remaining exponent is $(c-1)/2\bmod2$. These coprimality statements justify multiplication and inversion of the symbols.

If $H$ has an odd prime factor, pair divisors $a$ with and without that prime. The parity of $d$ does not change. Otherwise $4\mid H$ and the two divisors $1,2$ both leave $d$ even. In both cases the exponents sum to zero modulo two, proving (3). Now (1) contradicts (2) and (3).

This extends the [sampled quotient calculation](jacobi-table.md) to these even indices too. The short contradiction is related to Granville's proof of Theorem 3 at a discriminant prime. No priority claim is made.

## 3. Where complex roots enter

A second proof of (3)'s obstruction uses the [comparison at conductor $q$](angle-lock.md). In the two remaining coefficient classes its reference has constant sign and is a unit for the mixed conductors here. The Lucas form is positive at every embedding for real roots. A return would require a nonconstant Legendre bit from these constant signs. For complex roots the signs instead cut out an interval.

For $(P,Q)=(1,2)$, $q=5$ has rank 6, but $U_{30}=-5^2\cdot11\cdot89$ has no witness. Here $C_{30}=-5$. This disproves the unconditional complex analogue with the same threshold. It is consistent with an eventual result for this sequence.

## Verification

[ReturnQuotient.lean](ReturnQuotient.lean) proves the congruence in (2) from divisibility and coprimality and excludes $q y^2$ given the two input symbol values. It uses the plus-sign convention $C=-Q$. It does not formalize Granville's corollaries, the product in §2 or the complete return theorem. [Rebuild instructions](checkpoint-returns.md).

[Integer checks](audit_return_rank.py) use 15,305 cases of actual returns, including 10,423 real cases and 5,342 comparisons of (3) in its coefficient classes. The scan tests the absolute square class, which alone need not characterize failure if two is also present. Run `python3 -B audit_return_rank.py`.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the research, checks and formalization. Independent review is pending.
