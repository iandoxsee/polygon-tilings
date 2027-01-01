# Transport at a prime of the cofactor

[Lean proof](ExactRoute.lean) · [Independent checks](audit-exact-route.py) · [One square](squarefree-frontier.md)

Let $P,Q$ be admissible. Write $n=mp>12$ squarefree, $m$ divisible by an odd prime, $p\ge5$ prime. Consider the difficult case where the [correction](OneSquare.lean) is 1. This holds, for example, when $p$ is the largest prime of $n$ and either $p\nmid U_m$ or $m>p+1$. When $p$ is largest, a returning prime must be $p$ and have rank $m\mid p\pm1$. Here failure forces a **positive square**
$$
Y_p,\qquad Y_a=\prod_{j\mid m}U_a(V_j,Q^j)=\prod_{j\mid m} U_{aj}/U_j.
$$
The sign follows from $Y_p\equiv1\bmod3$. The arguments below apply to both signs of the discriminant, including $8\mid Q$ and odd $Q$.

## Short test

Take any prime $\ell$ first dividing at $m$, write $p=r+2km$ with $k\ge0$ and $r>0$. Then

$$
\boxed{\quad rpY_r\text{ nonsquare modulo }\ell
  \quad\Longrightarrow\quad \text{a witness at }mp.\quad}
$$

Zero counts as a square. In particular, at $p\equiv1\bmod 2m$ it suffices that $p$ be a quadratic nonresidue modulo any such $\ell$. This criterion uses no data from $U_{mp}$. In general choosing $r$ least positive requires terms only up to $mr<2m^2$. The test has little computational advantage at $p<2m$, though a small modulus can still suffice.

[ExactRoute.lean](ExactRoute.lean) proves the identity below as `exactTransport`, the implication as `exactRankWitness`, the stated largest-prime version as `largestRankWitness` and the residue-one case as `rankNonresidue`. The first witness theorem takes the orientation and absence of correction explicitly. The largest-prime versions derive both. All use an explicit list of prime factors and an exact rank certificate including $U_{m+1}\ne0\bmod\ell$.

### Proof

Set $C=U_{m+1}\bmod\ell$, nonzero by the rank and coprimality (a prime of $Q$ cannot divide a positive term, and two consecutive zeros would propagate backwards). The recurrence gives $U_{i+m}\equiv C U_i$. Hence all factors at proper $j\mid m$ transport by $C^{2kj}$, since $\ell\nmid U_j$.

At the final factor both numerator and denominator vanish. Before reducing, [LucasLift.linear](LucasLift.lean) gives $L_a=U_{am}/U_m$ and
$$
 L_a C\equiv a C^a\pmod\ell.
$$
Thus $r L_p=p L_r C^{2km}$ in the residue field, even if $\ell$ divides a multiplier. Multiplication gives
$$
 r Y_p=pY_r (C^{k\sigma(m)})^2,\qquad \sigma(m)=\sum_{j\mid m}j .
$$
If $Y_p=z^2$, then $rpY_r=(rz/C^{k\sigma(m)})^2$. The Lean induction constructs the nonzero square factor without computing $\sigma(m)$.

### Eliminating the product at either sign

A paper refinement works whenever $p\equiv\varepsilon\bmod m$, $\varepsilon=\pm1$. At an odd prime $\ell$ of rank $m$, failure requires $\varepsilon p$ to be a square modulo $\ell$.

Indeed, the recurrence matrix to power $m$ is $C I$ modulo $\ell$ by its action on the consecutive terms at $0,1,2$. Thus $C^2=Q^m$ by determinants. Write $p=km+\varepsilon$. For $\varepsilon=1$ the same proof gives $Y_p=pC^{k\sigma(m)}$. For $\varepsilon=-1$, extend the recurrence backwards using $Q\ne0$ in the field. Then $U_{-j}=-U_j Q^{-j}$ by induction. The factors for proper divisors of $m$ become $-C^{kj}Q^{-j}$. The final factor is $pC^{p-1}=pC^{km}Q^{-m}$. The number of proper divisors is odd, since $m$ is squarefree and greater than one. Therefore $Y_p=-p C^{k\sigma(m)}Q^{-\sigma(m)}$. Both conclusions follow because $\sigma(m)$ is even, having a factor $1+q$ for an odd prime $q\mid m$.

For example if $m=3$, any $\ell\equiv1\bmod4$ dividing $P^2-Q$ has exact rank 3 by coprimality. Thus for every prime $p\ge5$ with $p\nmid P^2-Q$ that is a nonresidue modulo $\ell$, the index $3p$ has a witness. This argument has no discriminant sign or dyadic condition.

## How much does this cover?

The following counting corollary is a paper argument. For any given $P,Q,m$ as above, take $h$ distinct odd primitive primes $\ell_i$ at $m$, away from the discriminant. For each, $m\mid\ell_i\pm1$ by the root ratio order, so $2m$ is coprime to every $\ell_i$. Bilu, Hanrot and Voutier's primitive divisor theorem supplies at least one for every $m>30$. That external theorem is used only here.

Fix **any** unit class modulo $2m$ for $p$. Use CRT to choose a positive representative $r$ avoiding all $\ell_i$. For all primes $p\ge r$ of this class that are larger than $m+1$ and do not divide $U_m$, the test applies. Each $Y_r$ is a unit at every $\ell_i$. Indeed at $j<m$ we have $m\nmid rj$ and the zero indices are precisely the multiples of $m$ by periodicity up to $C$. At $m$ use $L_r C=rC^r$.

Therefore each prime $\ell_i$ prescribes exactly one of the two quadratic classes of $p$ necessary for failure. These choices are independent by CRT. Among the reduced residue classes lifting the chosen class to modulus $2m\prod_i\ell_i$, a fraction **$1-2^{-h}$** is certified. Equidistribution of primes in fixed arithmetic progressions gives the same relative prime density for these classes. The exclusions above remove only finitely many primes for fixed coefficients and $m$. There is no uniform bound here on the size of $U_m$.

In practice one can keep the least positive $r$ separately for each $\ell_i$ and increase by $2m$ if $\ell_i\mid r$. The argument is local and applies within the finite interval left by the effective height theorem. Its value is an explicit certificate without computing a height bound. It provides no contradiction on the remaining $2^{-h}$ fraction and gives no automatic supply for small cofactors lacking primitive primes. A returning $p$ also needs separate treatment, since its correction would cancel the varying quadratic character of $p$.

## Independent checks

Run `python3 -B audit-exact-route.py`. The audit uses the original integer recurrence and exact division, then checks the explicit square factor for 19,772 parameter and modulus choices including 1,254 with $\ell\mid rp$. It also checks 8,436 signed reductions. Of 6,334 obstruction instances confirmed by stripping the discriminant and **every earlier term**, 3,574 have positive $Y_p\equiv1\bmod24$. Counts include different auxiliary primes for the same sequence and index.

At $(P,Q,n)=(1,5,1001)$ the [earlier screen](squarefree-frontier.md) was inconclusive. Use $p=13,m=77,\ell=15557396009$. The least representative is $r=p$ so there is no shortening here. Exact division gives $Y_{13}\equiv3007497826\bmod\ell$ with Euler residue $-1$. The same prime and short product certify all $p\equiv13\bmod154\ell$ with $p>78$ and $p\nmid U_{77}$.

## Relation to the earlier squarefree argument

Rechecking the block logic of [Squarefree complete](../sieve/squarefree-complete.md) did not identify an error in the two large-block contradictions. For the missing endpoint, $v=2Dh-1$ is 2 modulo 3 and neither test selects it in the second half. For the extra endpoint, the sum over the affine terms reduces to the first position since the rest have length divisible by $2h$. In the final block the indicator vanishes in parity by the mass equality. These checks are conditional on the prescribed arithmetic targets. They do not verify the Hilbert-symbol comparison, the derivation of those targets or all the small levels. In particular the implication that failure forces a returning prime already uses the coefficient family. The present test addresses the opposite possibility directly and does not import those targets.

