# Pairing a returning prime with a different index prime

[Lean](CrossReturn.lean) · [Audit](audit-cross-return.py) · [Previous test](neighbor-axis.md)

Let $P,Q$ be admissible. Suppose $q$ is a prime off the discriminant of rank $H$, and $H$ has **any prime factor $p>12$**. Write $q^\circ=q$ when $q\equiv1\bmod3$, and $q^\circ=-q$ otherwise.

**If $q$ is a nonsquare modulo 5 or $q^\circ$ is a nonsquare modulo 11, every $Hq^a$ for $a\ge1$ has a witness.** This is independent of coefficient parity, the real or complex root case, divisibility of $H$ by other primes, and the multiplicities in $H$. By the rank bound $H\mid q\pm1$ and the parity of the primes we have $q>p$.

The case modulo 5 is already known. For 11, the [previous paired test](neighbor-axis.md) required a factor of $H$ congruent to $\pm1$ modulo 10 and a factor congruent to $\pm1$ modulo 12. The [earlier moving-prime test](../sieve/return-filter.md) instead asked for both conditions on $q$ and a specific signed square. We can now use $p$ and $q$ jointly even when **neither** is $\pm1$ modulo 12.

## General test

Take any odd auxiliary prime $\ell$ with $\ell+1<q$. At **each** of $d=\ell-1,\ell+1$, choose an odd prime $p\mid H$ and any one of these rules. Both choices may depend on $d$.

* $p\equiv\pm1\bmod d$.
* $p>\ell+1$ and $q\equiv\pm1\bmod d$.
* For a sign $s=\pm1$ and nonnegative integers $k,h$, we have
$$
 q=sp+kd,\qquad pq=s+hd,\qquad k+h\text{ even}.
$$

If both sides are covered and $q^\circ$ is a nonsquare at $\ell$, every $Hq^a$ has a witness. See `crossPowers` in the Lean file. No bound on $\ell,H,P,Q$ is needed. The parity condition in the last rule holds automatically if $q\equiv sp\bmod d$ and $q^2\equiv1\bmod 2d$, by substituting $p=s(q-kd)$.

At 11 we may assume $q\equiv\pm1\bmod10$, since otherwise 5 already suffices. The second rule handles 10. For 12 every prime above 3 is $\pm1$ or $\pm5$ modulo 12. If both are $\pm5$, take the sign with $q\equiv sp\bmod12$ and use $q^2\equiv1\bmod24$. The other cases use the first two rules.

## Why composition works

As in [the earlier argument](neighbor-axis.md), sample to the squarefree index and pair terms along $p$. At each sampled pair of coefficients, abbreviate the sequence by $U$ and put $L_i(j)=U_{ij}/U_i$, computed integrally. The pair to test is $U_qL_p(q)$. Both entries are units at $\ell$ by the earlier rank bound for the $q$ axis. The cases $\ell\mid Q$ or repeated roots follow from the previous argument for any odd $p$. Otherwise the original root ratio has order dividing one neighbor $d$ of $\ell$. That relation persists after sampling and gives $U_d=0$ modulo $\ell$ unless the sampled roots coincide.

The first rule is the earlier pairing. For the second rule the same pairing with $p,q$ interchanged gives $U_p L_q(p)$ square. Here $U_p$ is a unit, and
$$
 (U_q L_p(q))U_p^2=U_q^2(U_p L_q(p)).
$$
For the last rule put $C=U_{d+1}$ so $U_{j+d}=CU_j$ modulo $\ell$. When $s=1$ we obtain
$$
 U_q=U_pC^k,\qquad U_pL_p(q)=U_{pq}=C^h,\qquad U_qL_p(q)=C^{k+h}.
$$
For $s=-1$ the recurrence backwards gives $U_{-i}=-U_i/Q^i$, so
$$
 Q^p U_q=-U_pC^k,\qquad Q U_pL_p(q)=-C^h,\qquad
 Q^{p+1}U_qL_p(q)=C^{k+h}.
$$
Both exponents are even. These calculations avoid dividing by $U_p$ in the third rule. Multiplying pairs forces a unit square at $\ell$ for the entire product. The exact signed-square reduction forces $q^\circ$ to be square there under failure. The transfer to all exponents is the same as for the earlier test.

## Scope and checks

Run `python3 -B audit-cross-return.py`. Across 17,856 residue cases including repeated roots and zero second coefficients, the direct recurrence confirmed unit squares for paired terms, including both signs in the third rule.

Consider $(P,Q,H,q)=(1,288,29,521)$ and $(1,1224,19,571)$. Each has $8\mid Q$, negative discriminant, and the indicated rank by recurrence. In both examples $\ell=11$ works and neither $H$ nor $q$ is $\pm1$ modulo 12. For every odd prime $\ell<q-1$ where $q^\circ$ is nonsquare, the audit finds at least one neighbor on which neither prime is $\pm1$. Thus even allowing the first two rules on different sides misses these examples. This comparison concerns the congruence tests alone.

The new rule permits arbitrarily large primes and coefficients. For fixed $H=19$, impose $q\equiv571\bmod(19\cdot 12\cdot 5\cdot 11)$ with $q$ prime. These primes are unbounded by Dirichlet, and $q\equiv1\bmod19$ allows choosing roots $1,g$ modulo $q$ with $g$ of order 19. To realize admissible coefficients, scale the roots by $(1+g)^{-1}$, take $P=1$, and choose any positive $Q\equiv g/(1+g)^2\bmod q$ divisible by 8. The rank is 19 and $P^2/Q$ is nonintegral, excluding torsion. Every such return is covered for all exponents.

The test still needs a nonsquare at an auxiliary prime where both neighbors are covered. A finite collection of auxiliary primes cannot settle all returns by this mechanism. For instance primes $q\equiv1$ modulo all of them and modulo $3H$ simultaneously always survive those tests and the same construction realizes rank 19 when $H=19$.

