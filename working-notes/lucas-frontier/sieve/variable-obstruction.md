# A limit of any fixed set of rational tests

**Proposed theorem for review.** Consider only the [single-prime projection](shifts.md#1-project-to-a-single-prime) at the largest prime $q$ for squarefree $N=hq$. Fix any finite list of nonzero rational test multipliers, reduced modulo $q$. There are squarefree odd $h$ and arbitrarily large primes $q=ch-1$ with $c\equiv2\pmod4$, for which one common cutoff $0\le k<hq/2$ satisfies **all** these projected sign equations with the returning-prime bit.

In fact the cutoff can come from actual Lucas coefficients in our family, with $q$ appearing for the first time at $H=2^\beta h$, $\beta=0$ or $1$, and to order one in the cyclotomic factor at $Hq$. It satisfies the [two adjacent exponent restrictions](sqfree.md#4-two-adjacent-exponents).

**Scope.** The examples are designed for a fixed list at the largest-prime projection. No assertion is made that the other primes divide the cyclotomic factor to even order. These are not counterexamples to Granville's conjecture. The result leaves open tests depending on the input, other conductors, and the extra arithmetic constraints such as the divisor signs in [§3](sqfree.md#3-testing-more-integers).

**Quantitative version.** For a positive integer $L$ divisible by 4 take the list of $T$ tests consisting of $-1$ and every reduced positive $a/b$ with $ab\mid L$ except $1/1$. Any prescribed vector of $T$ binary real contributions occurs in the construction. One may choose *any* number $r$ of prime factors of $h$ for which $2^r-1\ge T$. Thus six prime factors suffice for $L=60$ or $120$, having 45 or 63 tests respectively. Any finite rational list is covered by choosing a suitable $L$, since changing a multiplier to its negative adds the $-1$ equation to both sides.

This also handles finitely many **fixed rational shifts relative to the chosen conjugate**. Indeed $E_r(z^u)=E_{ru}(z)/E_u(z)$, so include $ru$ and $u$ in the fixed list. Here $r,u$ are fixed rationals interpreted as odd lifts modulo $q$. An input-dependent shift, for example multiplication by $h$, falls outside this argument.

**Why this can happen.** Put the prime factors of $h$ so far apart that each new divisor can prescribe a digit of the same real number without disturbing the earlier digits. The second step is to prove that these digits can actually produce every vector of answers.

![Nested choices of a single cutoff, and example ranks](variable-obstruction.svg)

## 1. Independent coarse cells

Put $R=2L$. Choose primes $p_1,\ldots,p_r$ all $1\bmod 8LR$, with $p_1>8(LR+1)$ and
$$
 p_i>(LR+1)\prod_{j<i}p_j\quad (i>1).
$$
Set $h=\prod_i p_i$. The divisors of $h$ in increasing order have successive ratios greater than $LR+1$. Indeed at the largest prime on which the two products differ, that prime outweighs all smaller primes by this factor.

Choose a prime $q\equiv2h-1\pmod{hR}$ as large as needed. This progression is reduced since $h\equiv1\pmod R$, so both prime choices are possible by Dirichlet's theorem. Then $e=-1$, $q\equiv1\pmod R$ and $c=(q+1)/h\equiv2\pmod R$. For each $d\mid h$ the step $t=ch/d$ is $2\bmod R$ and $d\equiv1\pmod R$.

In the [shared-height formula](variable.md) we can prescribe
$$
 x_d=\lfloor LdX\rfloor\bmod LR
$$
arbitrarily and independently for every $d>1$, with $J_d=1\bmod R$ for every $d$ and $U=2L-1\bmod LR$. Start in the interval
$$
 \frac12-\frac{2}{8L}<X<\frac12-\frac{1}{8L}.
$$
Thus $x_1=L/2-1$. At each successive divisor $d>1$, the condition $x_d=x$ specifies intervals of width $1/(Ld)$ repeated with period $R/d$. The previous interval contains a full such interval since its length exceeds the period plus the width. This includes the first step by the stronger condition on $p_1$.

The remaining interval has width $1/(Lh)$. Put $z_0=1/2-3/(8L)$ and $z=z_0(1-1/h)$. For $q>RLh$, choose $X$ inside the interval with
$$
 qX=AR+1+z,\quad A\in\mathbb Z.
$$
Then $k=hqX$ is integral since $8L\mid h-1$. For each $d\mid h$, the number $dz=(d-1)z_0+z_0(1-d/h)$ has integer part divisible by $R$, so $J_d=\lfloor qdX\rfloor\equiv1\bmod R$. Also $2-1/L<1+z+X<2$, giving $U$ as claimed.

## 2. One variable spans the test space

All divisors now have the same vector $V(x)$ as a function of their coarse cell. We prove the vectors $V(x)+V(0)$ span $\mathbb F_2^T$. It suffices to analyze first differences.

For a fraction $a/b$ consider its single floor sum in [the shared-height formula](variable.md), before adding the $1/1$ sum. It changes only at $x=(L/a)w$. Here $I$ can be represented by $2a-1$ since $U=2L-1$ modulo $LR$. The base term is unchanged. For $w\ge a$ the change is exactly
$$
 \#\{u\in\mathbb Z:1\le u\le2w-2a,\quad b\mid u,\quad u\equiv w\bmod a\}\pmod2. \tag{1}
$$
Indeed the new boundary contribution $D_w$ counts these $u$ up to $2w-1$ using $t=2,d=1,e=-1$. The change in $H_v(I)$ from $v=-w$ to $-w-1$ occurs when $i-ay-w\equiv0\bmod ab$ and $Ky+i\equiv0\bmod b$. This sets $y=(i-w)/a\bmod b$ for $i\equiv w\bmod a$ and requires $i\equiv2w\bmod b$. Substituting $u=2w-i$ removes precisely the last $2a-1$ positions. We need no formula for smaller $w$. For $1/1$ the change is always even. The $-1$ bit changes exactly at multiples of $L$.

Suppose a linear combination of these bits vanishes for every $x$. Eliminate numerators $a>1$ in decreasing order. Take a difference at $x=(L/a)w$, comparing $x$ and $x-1$, with $w$ prime to $a$. Only numerators divisible by $a$ change. Larger ones have already been eliminated, and neither the $-1$ nor the $1/1$ term changes.

For the coefficients $\lambda_b$ remaining at numerator $a$ let $B$ be the largest divisor of $L$ coprime to $a$, and put
$$
 G(z)=\sum_{b\mid B}\lambda_b[b\mid z].
$$
The allowed denominators are exactly $b\mid B$ since $a\mid L$. Write $w=a(n+1)+s$, $1\le s<a$, $(s,a)=1$. The positive integers congruent to $w$ modulo $a$ at most $2w-2a$ are exactly $s,s+a,\ldots,s+2an$. Thus
$$
 \sum_{j=0}^{2n}G(s+aj)=0.
$$
The identity holds for $0\le n\le B$, since $B\le L/a$ gives $w<aR$. At $s=1,n=0$ it gives $G(1)=0$. Subtracting consecutive identities gives
$$
 G(s+2an)=G(s+2an-a)\qquad(1\le n\le B).
$$
When $B$ is odd, $s=1$ covers every residue modulo $B$. When $B$ is even, $a$ is odd and at least 3, so $s=1,2$ cover the two parities. Since $(a,B)=1$, the function is constant, hence zero. Evaluating in ascending order at the divisors of $B$ gives $\lambda_b=0$ for each $b$.

Only numerator 1 and the $-1$ bit remain. At $x=Lw$ the first differences of the fraction bits are $\lfloor(2w-2)/b\rfloor\bmod2$ for $b\mid L$, $b>1$. At $w=1$ this kills the coefficient of the $-1$ bit. Subtracting the identities at $w$ and $w+1$ gives $G(2w-1)=G(2w)$ for $1\le w\le L$, now with $G(z)=\sum_{b\mid L,\ b>1}\lambda_b[b\mid z]$. Since $G(-z)=G(z)$, reflection covers the other adjacent pairs as well. Thus $G$ is constant, and $G(1)=0$. The same divisor argument kills all coefficients. This proves full span.

## 3. Realizing the target

Setting all free cells to zero gives the offset $V(L/2-1)+V(0)$, since $h$ has an even number of divisors. Represent the desired vector plus that offset as a sum of at most $T$ basis vectors $V(x)+V(0)$, assigning each to a different free divisor. Section 1 realizes these assignments simultaneously. In particular choose the target with entries
$$
 [2(r^{-1}\bmod q)>q]+\lambda_q(r),
$$
where $\lambda_q$ is the nonsquare bit.

For the angle restriction, $q\equiv1\bmod8$. Our construction gives
$$
 0<(q-1)X-AR<1<(q+1)X-AR<2.
$$
These are exactly the strict interval inequalities of [§4](sqfree.md#4-two-adjacent-exponents) with $\xi=\pi X$. Take a small open interval just above $X$ so that the same inequalities and $\lfloor hqX'\rfloor=k$ hold for all $X'$ in it.

## 4. Actual coefficients and the old prime

Fix either $\beta=0$ or $1$. We want $\xi/\pi=X'$ in this open interval, where $\xi=\theta$ or $\pi/2-\theta$ respectively and $\theta=\arccos(P/(2\sqrt Q))$. This gives exactly the desired cutoff by [the real-place comparison](comparison.md).

Since $H=2^\beta h\mid q+1$, take $\gamma$ of order $H$ in the norm-one group of $\mathbb F_{q^2}^\times$. Then $u=2+\gamma+\gamma^{-1}\in\mathbb F_q$ is neither zero nor four. For an arbitrarily large odd prime $P\ne q$ impose
$$
 Q\equiv P^2/u\pmod q,\qquad Q\equiv 2+4\beta\pmod8.
$$
The angle condition specifies an open interval for $Q=P^2/(4\cos^2\theta)$ of length a positive constant times $P^2$. For sufficiently large $P$ it contains consecutive terms in the progression modulo $8q$. At least one avoids divisibility by $P$. These coefficients are coprime and have $P^2<4Q$.

The reduced characteristic roots are distinct and nonzero. Their ratio satisfies $Y+Y^{-1}=u-2$, hence is $\gamma$ or its inverse. Thus $q$ first divides $U_H$. Moreover $q$ divides $U_{Hq}/U_H$ exactly once. In the ring generated by the roots write $x=\alpha^H$, $y=\alpha'{}^H$. Then $x-y$ is divisible by $q$, while $y$ is a unit modulo $q$. Expanding the quotient of $q$th powers gives
$$
 \frac{x^q-y^q}{x-y}\equiv qy^{q-1}\pmod{q^2}
$$
by the binomial theorem. Among the cyclotomic factors in this quotient only the one at $Hq$ can be divisible by $q$, by the order calculation in [§1](sqfree.md#1-the-cyclotomic-factor). This verifies the returning-prime bit.

The [binary rank check](variable-obstruction.py) checks the span for selected $L$ and evaluates one example from the original floors, including the interval inequalities. [Output](variable-obstruction.txt). With Python 3.10+ and SymPy run

~~~sh
python3 -B variable-obstruction.py | diff - variable-obstruction.txt
~~~

The [coefficient check](cutoff_example.py) constructs examples of both parities with the same $h,q,k$. It uses a power of three for $P$ and checks coprimality directly. It verifies the first index modulo $q$ by powering the Lucas matrix at $H$ and at $H/l$ for each prime divisor $l$ of $H$. Interval evaluations at rational multiples of $\pi$ check the cutoff. With mpmath and SymPy run

~~~sh
python3 -B cutoff_example.py | diff - cutoff_example.txt
~~~

In this example the five tests are $-1,1/2,1/4,2,4$. The [additional checks](cutoff_example.txt) show that $h$ passes while $2h$ fails, with real bit 1 and required bit 0. Even the extra fixed test 3 fails on this particular instance. Enlarging a list can catch a given example. The theorem says a new construction is possible for every enlarged finite list.

These illustrations are independent of the existence proof. No priority or end-to-end formal verification is claimed.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
