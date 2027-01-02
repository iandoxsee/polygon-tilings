# One square test and a bound on the old part

For $n>12$ put
$$
 O_n=\operatorname{lcm}_{p\mid n,\ p\ \mathrm{prime}} |U_{n/p}|,\qquad
 L_n=|U_n|/O_n,\qquad B_n=L_n/\gcd(n,L_n).
$$
For every admissible Lucas pair, **failure of the odd-multiplicity rule is equivalent to $B_n$ being a square**. No list of possible twists is needed. The test is the same for repeated and squarefree indices.

## Why a single gcd suffices

[Audit27.lean](Audit27.lean) proves this even for the more general integral layers of [SquareClass.lean](SquareClass.lean). Its key statement is that if $p\mid n$ is prime then $p^2\nmid L_n$. To see this, write $m=n/p$. Since $U_m$ divides the old part, $L_n$ divides the absolute value of
$$
 U_n/U_m=U_p(V_m,Q^m).
$$
The sampled pair is itself admissible. For $p\ge7$ a hit at index $p$ in this pair forces ramification, since otherwise its first rank would be $p$, impossible by the rank law. The existing ramification lemma gives valuation one. At $p=5$ the polynomial $a^4-3a^2b+b^2$ cannot vanish modulo $25$ unless $5$ divides both $a,b$.

At $p=2,3$ a hit in $L_n$ forces $p\mid m$. Otherwise the candidate bound from [ExceptionAudit.lean](ExceptionAudit.lean) gives $m\le p+1$, contradicting $n>12$. Sample first at $m/p$, obtaining another admissible pair $(a,b)$. The displayed quotient is then $a^2-2b$ at two or $(a^3-3ab)^2-b^3$ at three. In each case vanishing modulo $p^2$ would require both entries divisible by $p$. All three finite polynomial checks use Lean kernel evaluation.

Thus $B_n$ removes precisely the primes on the index, each to full multiplicity. Every other prime of $L_n$ is primitive with its original multiplicity by the existing layer lemmas. This proves the claim, including the possibility $B_n=1$.

[Admissible27.lean](Admissible27.lean) removes the infinite nonvanishing condition from the input test. Apart from $PQ(P^2-4Q)\ne0$ and coprimality it suffices to require $P^2\ne Q$, i.e. $U_3\ne0$. A zero term at a positive index would force $Q$ to be a unit by coprimality with that term. At $Q=1$, the exclusion of $U_3=0$ gives $|P|\ge2$ and strict growth of the absolute values. At $Q=-1$, induction gives $U_{k+1}\ne0$ and $P U_k U_{k+1}\ge0$.

## No repeated charge for common factors

[OldBound.lean](OldBound.lean) proves for every $n>1$ and any $H$ bounding both root moduli that
$$
 O_n \le (2H)^{n-\varphi(n)-1}.
$$
For characteristic roots $a,b$ define $F_d=\prod_{\zeta}(a-b\zeta)$ over primitive $d$th roots. Binet and cyclotomic factorization give $U_j=\prod_{1<d\mid j} F_d$. Each $F_d$ is an algebraic integer. Induction using the product identity and nonvanishing makes $F_d$ rational for $d>1$, hence integral in $\mathbb Z$. Consequently **every** $|U_{n/p}|$ divides the same nonzero integer
$$
 \prod_{1<d<n,\ d\mid n}|F_d|.
$$
The lcm divides it too. Bounding each linear factor by $2H$ and summing the totients gives the stated exponent. No equality between that product and the lcm is required.

## Independent arithmetic check

The rational abc reduction uses the three positive magnitudes $v^2,4q^n,du^2$ with $v=|V_n|$, $q=|Q|$, $d=|P^2-4Q|$ and $u=|U_n|$. One is the sum of the others, also for negative discriminant or negative $Q$. The gcd of the first two divides four by coprimality. The largest entry $c$ after dividing by the gcd satisfies $4c\ge H^{2n}$ when $H=\max(|a|,|b|)$, since both $|a^n+b^n|$ and $|a^n-b^n|$ are at most $2\sqrt c$.

Failure gives $L_n=r y^2$ with $r\mid n$. Equivalently, $rL_n=(ry)^2$. The prime support estimate of [RationalTriple.lean](RationalTriple.lean) therefore gives
$$
 \operatorname{rad}(abc)^2
 \le (4vqd)^2 O_n n u
 \le 2^{n-\varphi(n)+10} n H^{4n-\varphi(n)+7},
$$
where $abc$ now denotes the product of the three reduced positive integers. For the second inequality use $v,u\le2H^n$, $q\le H^2$, $d\le4H^2$ and the old-part bound. With $\eta=1/(2n)$ the coefficient of $\log H$ saved against $2(1-\eta)\log c$ is $\varphi(n)-9\ge3$ for $n>30$. The large threshold in the abc inequality remains. The [combined proof](finite-box.md) optimizes the choice of precision for the required one-unit margin and makes the bound explicit. Emptiness of the search remains open.

[Lean checks](audit27-checks.txt)
