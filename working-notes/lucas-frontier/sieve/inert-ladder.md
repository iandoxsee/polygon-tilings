# An inert prime in the companion sequence

**Proof draft for review.** In a quadratic extension of a finite field, the square of an element can be a nonsquare in the base field. In the Lucas problem the relevant element is a power of a characteristic root. At an inert prime a zero of the companion sequence makes Frobenius negate that power. We can choose the index of the zero to make the same power appear in the cyclotomic factor we want to test.

Take nonzero coprime integers $P,Q$, with $\Delta=P^2-4Q$ and roots $\alpha,\beta$ of $X^2-PX+Q$ whose ratio has infinite order. Write
$$
 U_i=\frac{\alpha^i-\beta^i}{\alpha-\beta},\qquad V_i=\alpha^i+\beta^i.
$$
A witness at $n$ is a prime outside $\Delta$ first dividing $U$ there and occurring to odd order. We call an odd prime $\ell$ **inert** if $(\Delta/\ell)=-1$.

## Two consequences

**Real roots.** Let $Q=2^{2b}$, $b\ge2$, $P$ odd and $P^2>4Q$. If $P^2-3Q$ has a prime divisor $\ell\equiv5\bmod6$, then **every odd squareful index greater than one** has a witness. Squareful means each prime of the index occurs at least twice. For example $(P,Q)=(233,64)$ works since $233^2-192=47\cdot1151$. Neither $233+16$ nor $233-16$ is square.

**Complex roots.** For $(P,Q)=(1,6)$ there is a witness at $n=2^j p^k$, $p$ any odd prime, $k\ge1$, in all the following cases.

| $j$ | Allowed $p$ |
|---|---|
| $0,1$ | $p\not\equiv1\bmod128$ |
| $2$ | $p\not\equiv\pm1\bmod64$ |
| $3$ | $p\not\equiv\pm1\bmod32$ |
| $4$ | $p\not\equiv\pm1\bmod16$ |
| $5$ | $p\not\equiv\pm1\bmod8$ |

In particular the first row covers $p^2$ for all prime bases $p$ in 63 of the 64 reduced residue classes modulo 128. The first row at $k=1$ uses [the project's squarefree theorem](squarefree-complete.md) above index 30. The higher exponents use elementary local tests.

**Scope of the method.** These are the classes covered by this particular test. For $(1,6)$ the [linear bound](linear.md) already supplies $p^k$ and $2p^k$ whenever $p^k>39$. In particular it covers every omitted $p\equiv1\bmod128$. More generally the [two-exponent bound](mixed-binary.md) covers every $2^j p^k>78$ for this pair. The point of the table is the local proof.

![Five inert primes of V at power-of-two indices and their use at p=41.](inert-ladder.svg)

## 1. The adjacent indices

Let $h=(p-1)/2$, $s=2^{\max(j-1,0)}p^{k-1}$, $A=\alpha^s$, $B=\beta^s$, $M=AB$. The homogeneous cyclotomic factor is
$$
 C=\Phi_n(\alpha,\beta)=
 \begin{cases}
 (A^p-B^p)/(A-B),&j=0,\\
 (A^p+B^p)/(A+B),&j\ge1.
 \end{cases}
$$
Use an odd prime $\ell\nmid Q\Delta$ where the relevant denominator is nonzero. All reductions are in the residue field of the roots.

* If $\ell\mid V_{hs}$ then $A^h=-B^h$ and $C=(A^h)^2$ in **both** rows. Thus $(C/\ell)=(\Delta/\ell)$.
* If $\ell\mid V_{(h+1)s}$ then $A^{h+1}=-B^{h+1}$. Since $p=2(h+1)-1$, we obtain $C=-(A^{h+1})^2/M$ for $j=0$ and $C=(A^{h+1})^2/M$ otherwise.
* If $\ell\mid U_{(h+1)s}$ the latter formulas still hold, now with $A^{h+1}=B^{h+1}$.

In each case where $A^i=-B^i$, its square has symbol $(\Delta/\ell)$. Indeed the $\ell$th power fixes $A^i$ or sends it to $-A^i$ according as the roots split or are exchanged. Euler's criterion gives the assertion. When $A^i=B^i$ the symbol of the square is always one.

As in [the order argument](odd-orbit.md#1-the-only-possible-extra-odd-factor), an odd index prime $p$ dividing $C$ must have reduced ratio of order $2^j$. For $j=0$ this requires $p\mid\Delta$, for $j\ge1$ it requires $p\mid V_{2^{j-1}}$. If $p\mid Q$ it cannot divide $C$. When $C$ is odd, failure thus forces $C$ to be a signed square or $p$ times a signed square, with the second alternative subject to this order test.

## 2. The rank-six test

Suppose $\ell\equiv5\bmod6$ divides $P^2-3Q$. Then $\ell\nmid Q$, $\Delta\equiv-Q$, and
$$
 (\Delta/\ell)=(-3/\ell)=-1
$$
by quadratic reciprocity. The ratio of the reduced roots has order six since it satisfies $X^2-X+1=0$.

Take $j=0$, $p\equiv3\bmod4$, $p^k>3$. Then $(C/\ell)=-1$ without any restriction on the exponent. For $p\equiv7\bmod12$ the reduced $A/B$ has order six, and $h\equiv3\bmod6$. Hence $A^h=-B^h$. For $p\equiv11\bmod12$ we have $6\mid h+1$, so $A^{h+1}=B^{h+1}$ and the symbol is $(-Q/\ell)$ as $s$ is odd. Finally for $p=3$ we have $3\mid s$, $A/B=-1$ and $h=1$. The denominator is nonzero throughout. This test also excludes negative squares when $\ell\equiv5\bmod12$.

For $Q=2^{2b}$ in the real-root claim, $C$ is positive and odd. The [prime-index Jacobi argument](squarefree-signs.md#prime-mp) on the sampled roots $A,B$ excludes $p$ times a square since $4\mid M$ and $A+B$ is odd and coprime to $M$. Its prime-index step only uses divisibility by four. This proves the missing prime powers. The [three-root argument](three-roots.md) gives all other indices in the real-root claim.

## 3. A power of two chosen from the index

Let $H$ be the even member of $\{h,h+1\}$. Put $d=v_2(Hs)$. Every inert prime $\ell\mid V_{2^d}$ divides $V_{Hs}$, since the multiplier $Hs/2^d$ is odd. In this case $A/B$ has order $2^{v_2(H)+1}\ge4$, so both denominators in §1 are nonzero. Indeed the original ratio has order $2^{d+1}$, and raising to $s$ removes precisely its factor $2^{v_2(s)}$.

Consequently $C$ is nonsquare modulo $\ell$ whenever $H=h$, for all $j$. It is also nonsquare when $H=h+1$ and $j\ge2$, since $s$ is then even and $M$ is a square. This test works in either discriminant sign. In the real case when $j\ge2$ and $n\ge13$, [the return theorem](return-rank.md) excludes the old-prime alternative, so an inert prime here already gives a witness.

For $(1,6)$ we have $\Delta=-23$. The following primes are inert and divide $V_{2^d}$ in the column indicated. Check by $V_{2i}=V_i^2-2Q^i$ and Euler's criterion.

| $d$ | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| $\ell$ | 11 | 7 | 191 | 1759 | 383 |

For $2\le j\le5$ the condition $d\le5$ is exactly $p\not\equiv\pm1\bmod 2^{8-j}$, since $d=j-2+\max(v_2(p-1),v_2(p+1))$. For $j=0,1$ and $p\equiv1\bmod4$ the condition is $p\not\equiv1\bmod128$.

For $j=0$ and $p\equiv3\bmod4$ use §2 with $\ell=17$ and $p^k>3$. For $j=1$ and $p\equiv3\bmod4$, the same prime works when $p\ne3$ since the two quotients have opposite signs in the second adjacent-index test and $-1$ is a square modulo 17. For $p=3$ and $j=1$, $k\ge2$, the reduced ratio modulo 13 has order 12 ($13\mid V_6$ and $13\nmid V_2$). Hence $A/B$ has order four, giving $C=V_{3s}/V_s=V_s^2-3M=-M$ modulo 13. This is a nonsquare as $(-6/13)=-1$.

## 4. Square signs and returns for the complex example

First set aside $j=0,1$ with $k=1$. At indices above 30 use the [squarefree result](squarefree-complete.md). The smaller cases have the following witnesses, by direct recurrence in the order shown.

| $n$ | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Witness | 5 | 19 | 29 | 5059 | 42509 | 1609901 | 379 | 47 | 1277 |

| $n$ | 6 | 10 | 14 | 22 | 26 |
|---|---:|---:|---:|---:|---:|
| Witness | 17 | 151 | 1049 | 43 | 181 |

All remaining cases have $s\ge2$, so $M=6^s\equiv0\bmod4$. In either quotient $C\equiv V_s^{p-1}\equiv1\bmod4$ by the recurrence, as the trace is odd. Thus $C$ cannot be a negative square. It remains to check possible factors of $p$.

* For $j=0$ only $p=23$ can occur. Failure would require $C=-23y^2$ by the congruence modulo four. But modulo five the reduced ratio has order three and $3\mid h+1$, giving $C=-1\bmod5$ by §1 with $Q\equiv1$. This contradicts $(-23/5)=-1$.
* For $j=1$ no prime divides $P=1$.
* For $j=2$ only $p=11$ divides $V_2=-11$. For $k\ge2$, $8\mid M$, so $C\equiv1\bmod8$, excluding $\pm11$ times a square. At $k=1$ direct recurrence gives $C=-11\cdot1131769$, with $1063^2<1131769<1064^2$.
* For $j=3$ only $p=7$ divides $V_4=49$. Failure would require $C=-7y^2$ by reduction modulo four, impossible since $C\equiv1\bmod3$ by the same trace recurrence with $3\mid M$.
* For $j=4,5$ a return requires $2^j\mid p\pm1$, incompatible with the stated residue restriction.

This proves the table.

## Checks and scope

Run [audit_inert_ladder.py](audit_inert_ladder.py) with Python 3. The integer computations include 774 rank-six checks for $(233,64)$, 7,056 modular character checks for $(1,6)$ and 371 direct witness tests from the latter set. The direct tests strip all earlier factors using the terms at maximal proper divisors, since the first index divides every index where a given prime occurs.

The inert-prime condition can fail at a power of two. For $(1,6)$ we have
$$
 V_{64}=51522049\cdot256705388684544001 .
$$
Both factors are primes congruent to one modulo 128. Their order is 128, so both split. The script verifies primality by exhibiting units of order one less than the proposed primes.

**An adaptive repair.** Use an odd multiple of 64 selected from the divisors of $h$. For instance if $p\equiv1665\bmod3328$ then $h$ is an odd multiple of $832=64\cdot13$. The prime 1663 is inert and divides $V_{832}$, so divides $V_{hs}$ for $j=0,1$. The denominator in §1 cannot vanish since $(A/B)^h=-1$ and $h$ is even. Thus $p^k,2p^k$ have witnesses for every $k\ge1$, extending the first row to a further progression including $p=4993$. This leaves open whether suitable inert primes occur for all large $h$ of interest.

All claims are paper arguments, including the dependencies linked above. No priority or Lean verification is claimed.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, checks and exposition.
