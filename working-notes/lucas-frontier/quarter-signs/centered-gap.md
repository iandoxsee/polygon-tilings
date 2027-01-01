# A square gap when the two coefficients are comparable

[Earlier height gap](height-gap.md) · [Exact correction](squarefree-frontier.md) · [Independent checks](audit-centered-gap.py)

This paper argument treats $P^2$ close to $Q,2Q,3Q$ or $4Q$. It includes both signs of the discriminant and works at arbitrarily large squarefree indices. It also handles some returns because the leading coefficient can supply exactly the correction prime.

Let $n>30$ be squarefree. Write $d=\varphi(n)/2$, $k=\lfloor d/2\rfloor$ and $H(B)=2^{5d+4}B^d$. Choose a row of the table, let $E=P^2-cQ$, and set $a=1$ except in the stated special case.

| $c$ | Order $s$ | Special case with $a=p$ prime | Degree condition |
|---|---|---|---|
| 1 | 3 | $n=3p$ | all |
| 2 | 4 | none | even $d$ |
| 3 | 6 | $n=6p$ | even $d$ |
| 4 | 1 | $n=p$ | all |

**Claim.** For admissible coefficients, suppose $a\mid E$ and the correction $t$ of the exact criterion equals $a$. There is a witness at $n$ if
$$
 |P|^{2k+2-d}>2H(9an^2)\,|E/a|^{k+1}. \tag{1}
$$

When $a=1$ this directly attacks ordinary squares. When $a=p$, divisibility $p\mid E$ already forces $t=p$. For $c=4$ this is the prime index dividing the discriminant. For $c=1,3$ use $U_3=P^2-Q$ and $U_6=P(P^2-Q)(P^2-3Q)$. Coprimality and $p\ge7$ ensure the first positive zero is respectively $3,6$ with nonzero discriminant modulo $p$. For rank 6, the first zero divides 6 by strong divisibility, and $U_2,U_3$ are units. Thus the special rows have no additional rank hypothesis.

**Example.** For every squarefree $n>30$ having at least two odd prime factors and satisfying $r(r+1)<n$ for each prime divisor $r$, take $Q=P^2+1$. Then $t=1$ by the rank bound, $3p$ is excluded by the size condition, and $d$ is even. Every $|P|>\sqrt{2H(9n^2)}$ works by row 1. The coefficients are coprime, $P^2/Q$ is nonintegral and the discriminant is negative. Here $P^2$ and $Q$ have essentially equal sizes, outside both earlier ranges. Row 1 also works for $n=3p$ and $Q=P^2+p$ at every sufficiently large $P$ prime to $p$, now with the correction $p$.

## Proof

For a primitive $n$th root $\zeta$ put $c_j=2+\zeta^j+\zeta^{-j}$ for unit indices up to sign. The homogeneous cyclotomic factor is
$$
 A_n=\prod_j(P^2-c_jQ).
$$
By the [divisor product identity](height-gap.md#reduction), $|A_n|$ differs from the product of absolute divisor terms by a square factor. Failure implies $a|A_n|$ is a square, since the correction is $a$. As $a$ is squarefree, $|A_n|=a z^2$ for some integer $z$.

Let $\tau$ be a primitive $s$th root so $c=2+\tau+\tau^{-1}$. We have
$$
 b=\prod_j(c-c_j)=\tau^{-d}\Phi_n(\tau),\qquad |b|=a.
$$
For the second equality choose a prime $r\mid n$ not dividing $s$. Such a prime exists since $n$ is squarefree and $n>30$. With $m=n/r$, use $\Phi_n(Z)=\Phi_m(Z^r)/\Phi_m(Z)$. The root $\tau^r$ is $\tau$ or its conjugate, so the quotient has absolute value one unless $m=s$. In that case differentiating numerator and denominator at the common simple zero gives absolute value $r$. This proves the table since $s=4$ cannot divide a squarefree $n$.

Now use the **same integer approximation in every row**. Put
$$
 F(X)=\frac1b\prod_j(c-c_j+a c_j X),\qquad
 x=\frac{E}{aP^2},\qquad W=|P|^d.
$$
The coefficients of the numerator are integers by Galois symmetry and integrality, with those in positive degrees divisible by $a$. Hence $F$ is integral with constant term one. Its linear factors after normalization have distinct slopes $a c_j/(c-c_j)$ because $c\ne0$. They have absolute value at most $9an^2$, since $0<c_j<4$ and
$$
 |c-c_j|=|\tau-\zeta^j|\,|\tau-\zeta^{-j}|\ge (4/(sn))^2.
$$
Indeed distinct roots of order dividing $sn$ are separated by at least $2\sin(\pi/(sn))\ge4/(sn)$.

The [integer gap](height-gap.md#an-integer-gap) holds without a sign restriction on the slopes. Its proof uses only distinct nonzero slopes and the bound on their absolute values. All $W x^i$ through $i=k$ are integral since $a\mid E$. We have $E\ne0$ by admissibility, as equality would give the root ratio $\tau$ or its inverse. Inequality (1) implies both $2H(9an^2)W|x|^{k+1}<1$ and $2H(9an^2)|x|<1$, using $2k+2-d\le2$ and $|E/a|\ge1$.

Consequently $F(x)>0$ and $W^2F(x)$ cannot be an integer square. But
$$
 W^2 F(x)=c^d A_n/b,
$$
which under failure is positive with absolute value $c^d z^2$. The degree condition makes $c^d$ a square, a contradiction.

## Limits

For fixed $E$ the condition excludes all sufficiently large $|P|$ in each applicable row. The required height grows with $n$. The first argument leaves intermediate ratios and unmatched prime corrections open. The next argument treats some intermediate ratios.

## Complementary obstruction from a large prime power

The very same truncation works in the other direction. It gives a condition **away from the four centers**, using a prime power dividing $E/a$. Keep the degree and correction hypotheses and $a\mid E$, but drop (1). Write
$$
 L=E/a,\quad B=9an^2,\quad M=\max(P^2,|L|).
$$
Suppose some odd prime power $h$ divides $L$ with $\gcd(h,P)=1$. Suppose also that $F(L/P^2)>0$ or that the prime below $h$ is three modulo four. There is a witness if
$$
 \frac{P^2}{\gcd(P^2,L)}>H(B),
 \qquad h^{2k+2}>4 H(B) M^d. \tag{2}
$$
In the first inequality the gcd is at most $c$, since $\gcd(P,Q)=1$.

To prove this, reuse $F,W,x=L/P^2$ from above and let $T$ be the Taylor polynomial of $\sqrt F$ at zero through degree $k$. Put $D=4^k$ and $R=D^2F-(DT)^2$. The [earlier bounds](height-gap.md#an-integer-gap) give
$$
 D^2\|F\|_1+D^2\|T\|_1^2<H(B),
$$
with $DT,R$ integral and $R$ nonzero of degree at most $d$, vanishing through degree $k$. By the rational root theorem and the first inequality, $R(x)\ne0$ since the reduced denominator of $x$ is larger than every absolute coefficient.

Under failure $W^2F(x)$ is a square **up to sign**. The sign is positive by hypothesis or follows if $h$ lies above a prime $3\bmod4$, because $F(x)\equiv1$ modulo that prime and a negative unit square is impossible. More generally one may verify the sign directly or by counting real roots.

Then $X=DW\sqrt{F(x)}$ and $Y=DW T(x)$ are integers. Their difference of squares satisfies
$$
 0\ne (X-Y)(X+Y)=W^2 R(x)\equiv0\pmod{h^{k+1}}
$$
by clearing powers of $P^2$ and using the initial vanishing. Modulo the prime below $h$, $Y\equiv DW$ is a unit. Hence one factor absorbs the entire $h^{k+1}$. But
$$
 |X\pm Y|^2\le 2(X^2+Y^2)<2H(B)M^d
$$
by the coefficient bounds and $2k\le d$. This contradicts (2).

For instance if $|L|=h\ge P^2/2$ then $M\le2h$. The second inequality holds once $h^{2k+2-d}>2^{d+2} H(B)$. For $c=1$, take $h=3^m$ and choose $P$ within two of $\sqrt{3h/2}$, prime to three. For large $m$ we have $P^2/2<h<3P^2/4$. With $Q=P^2+h$ and any fixed balanced index as in the preceding example, $t=a=1$ and (2) holds for all sufficiently large $P$. Here $P^2/Q$ lies in $[4/7,2/3]$, separated from all four centers and from zero.

## Checks

The [integer audit](audit-centered-gap.py) computes $A_n$ by exact Möbius inversion from the recurrence. It checks 318 ordinary and 66 corrected cases at the edges of (1), including the exact rank or discriminant condition in each corrected case. Another 19 checks use (2) with a power of three and $P^2/Q$ between $4/7$ and $2/3$. These check the square exclusions directly, independently of the correction hypothesis.
