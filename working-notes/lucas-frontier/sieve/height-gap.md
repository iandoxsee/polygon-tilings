# A height bound for square values of a polynomial

[Complete Lean verification](gap-theorem.md) covers both height inequalities over arbitrary number fields. See also the [global comparison](gap-lean.md), [finite places](gap-branch.md) and [polynomial construction](gap-build.md).

**Proof draft for review.** A local square root can agree with one sign at some places and the other sign elsewhere. The [one-sided Padé test](square-index.md) works when one sign is guaranteed more than three quarters of the weight. Here **any guaranteed share above half** works at sufficient height. All logarithms are to base two.

Let $0\ne z\in K$ for a number field $K$. Use ordinary real absolute values, squared complex moduli and $(N\mathfrak p)^{-v_{\mathfrak p}}$ at finite places. Write $H=h_2(z)>0$ for the absolute logarithmic Weil height in bits. At the small places, those with $|z|_v<1$, put
$$
 w_v=-\frac{\log |z|_v}{[K:\mathbb Q]},\qquad
 \eta=\min_S\left|\frac{\sum_{v\in S}w_v}{H}-\frac12\right|,
$$
where $S$ ranges over subsets of the small places. The weights sum to $H$ by the product formula. However the gap $\eta$ depends on the field since extending it can split a weight.

**Cyclotomic case.** Let $F\in\mathbb Z[X]$ have degree $d\ge1$, constant term one and all roots on the unit circle. Suppose $F$ has a root of odd multiplicity. If $F(z)$ is a square in $K$, then
$$
 \boxed{H\eta^2\le 3d.} \tag{1}
$$
For example, if every split gives one sign at least 62.5% of the weight, then a square requires $H/d\le192$ bits. An earlier estimate here gave $200d$ on the right of (1).

![At guaranteed shares of 100%, 75%, 62.5% and 56.25%, the maximum height per degree for a square is 12, 48, 192 and 768 bits respectively.](height-gap.svg)

**General bound.** Allow any polynomial $F\in\mathbb Z[X]$ of degree $d\ge1$ with a root of odd multiplicity and $m=F(0)\ne0$ a square in $K$. Choose $c\in K$ with $c^2=m$ and write
$$
 F(X)=m\prod_{i=1}^d(1-\lambda_i X),\quad
 R=\max(1,|\lambda_1|,\ldots,|\lambda_d|),\quad
 C=\tfrac12\log |m|,\quad \rho=\log R.
$$
The moduli here are ordinary complex moduli. If $F(z)=y^2$ in $K$, we claim
$$
 \boxed{H\eta^2\le d\big(3(1+C)+\rho\big).} \tag{2}
$$
Neither squarefreeness nor the location of the roots is required in (2). The assumption on the constant term still matters. In particular, adjoining its square root can change $\eta$.

## 1. Choosing a sign

Assume $\eta>0$. Give each small place a sign as described below. By the definition of $\eta$, there is a sign $\sigma$ agreeing with the assignment at places of total weight at least $(1/2+\eta)H$. Call those places matching.

For $d=1$, write $F=m+aX$ and assign the sign minimizing $|c\mp y|_v$. At a matching finite place, $|c-\sigma y|_v\le |z|_v/|2c|_v$ because the product of the two factors is $-az$ and at least one factor has absolute value at least $|2c|_v$. Elsewhere at finite places use $\max(1,|z|_v)^{1/2}$ by integrality of $m,a$. In ordinary modulus at a matching infinite place the larger factor has modulus at least $|c|$, giving the bound $2^C R|z|$. At other infinite places use $4\cdot 2^C R\max(1,|z|)^{1/2}$. The product formula for $c-\sigma y\ne0$ now gives $H\eta\le (1+C)+(2+C+\rho)$, proving (2) since $\eta\le1/2$.

## 2. Building the approximation

For $d\ge2$ put
$$
 r=\left\lceil\frac d{2\eta}+\frac{d-1}{2}\right\rceil,\quad
 h=r-d,\quad s=r+h+1,\quad T=r(r+1)+h(h+1).
$$
Then $h\ge0$, $s-2<d/\eta\le s$ and $s\ge2d$. Write $q=4|m|$. The series $f=\sqrt{F/m}$ with $f(0)=1$ satisfies $q^j[X^j]f\in\mathbb Z$ by the binomial expansion, since $4^i\binom{1/2}{i}$ is integral. Also $f(X/R)$ is analytic and bounded by $2^{d/2}$ in the open unit disk.

We will find $A,B\in\mathbb Z[X]$ of degrees at most $r$, with $B\ne0$ and $A-Bf$ vanishing to order at least $s$. Define
$$
 L=\log(r+1),\qquad
 \ell=\frac{(1+C+\rho/2)T+h(2+L/2+d/2)}{d+1},\quad M=2^\ell .
$$
For $0\le j\le r$ choose each coefficient $B_j$ from the multiples of $q^{r-j}$ in $[0,M R^{j-r}]$. There are strictly more than
$$
 M^{r+1}(qR)^{-r(r+1)/2}
$$
choices of $B$. For every such choice, and also for a difference of two choices, write $b_i=[X^i]Bf$. Parseval's identity on circles tending to the unit circle gives
$$
 \sum_{i\ge0}|b_i|^2 R^{-2i}\le 2^d\sum_{j=0}^r |B_j|^2R^{-2j}
 \le 2^d(r+1)M^2 R^{-2r}. \tag{3}
$$
Indeed apply the bound for $f(X/R)$ to $B(X/R)f(X/R)$ before taking the limit.

For each $1\le k\le h$ record the integer $q^k b_{r+k}$. Its magnitude is at most $(qR)^k 2^{d/2}\sqrt{r+1}\,M$ by (3), so the number of values is less than four times that bound. The product of the latter bounds is at most the displayed lower estimate for the input count, by the choice of $\ell$ and $r+1-h=d+1$. Subtract two choices with the same record and retain their difference as $B$. Now $b_{r+1},\ldots,b_{r+h}$ vanish. Take $A$ to be the truncation of $Bf$ through $r$. Both $A_j$ and $B_j$ are divisible by $q^{r-j}$ for $0\le j\le r$.

By Cauchy–Schwarz and (3),
$$
 \|A(X/R)\|_1\le (r+1)M2^{d/2}R^{-r},\qquad
 \|B(X/R)\|_1\le (r+1)M R^{-r}, \tag{4}
$$
where the norm sums the absolute coefficient values.

## 3. The two height estimates

At finite places with $|z|_v<|q|_v$ and infinite places with ordinary modulus $|z|<1/R$, assign a sign making $cf(z)=\pm y$. The series converges there. Assign either sign at other small places. Choose $\sigma$ as in §1 and put $Z=cA(z)-\sigma y B(z)$.

**When $Z\ne0$.** At finite places use $\max(1,|z|_v)^{r+d/2}$. At matching finite places improve this to
$$
 |z|_v^s |q|_v^{-(h+1)} .
$$
Indeed when $|z|_v<|q|_v$, the terms of $Bf$ from index $i=s$ onward have coefficients bounded by $|q|_v^{-(i-r)}$. The first index gives the largest bound. When $|q|_v\le|z|_v<1$, divisibility in (4)'s polynomials gives $|Z|_v\le |z|_v^r$, which suffices. The total normalized cost of the finite denominators is at most $(2+2C)(h+1)$.

At infinite places, in ordinary modulus use
$$
 2^{1+C}(r+1) M 2^{d/2} R^{h+1}
 \max(1,|z|)^{r+d/2},
$$
with an extra factor $|z|^s$ at matching places. For $|z|<1/R$ use (4). At matching places apply Schwarz's lemma of order $s$ to $(A-Bf)(X/R)$ to gain $(R|z|)^s$ against the factor $R^{-r}$ in (4). For $|z|\ge1/R$, (4) gives the respective bounds on $A(z),B(z)$ with $R^{-r}$ replaced by $|z|^r$. Also $|y|\le2^{C+d/2}(R|z|)^{d/2}$. For $|z|<1$ in this range, the desired extra factor follows from
$$
 R^{d/2}|z|^{r+d/2}\le R^{h+1}|z|^s
$$
since $h+1\ge d/2$ and $R|z|\ge1$. Squaring at complex places before dividing the sum of logarithms by the field degree gives the stated cost once in total.

The product formula therefore gives
$$
 H D\le E,\qquad
 D=s\eta-d+\tfrac12\ge\tfrac12,\quad
 E=\ell+1+C+L+d/2+(2+2C+\rho)(h+1). \tag{5}
$$

**When $Z=0$.** Now $z$ is a root of the integer polynomial $P=mA^2-FB^2$. It is nonzero because $F$ has a root of odd multiplicity. By (4) and $\|F\|_1\le |m|2^d R^d$,
$$
 H\le\log\|P\|_1\le J=2\ell+1+2C+2L+d+d\rho. \tag{6}
$$
For the first inequality let $b$ be the leading coefficient. At finite places $\max(1,|z|_v)\le |b|_v^{-1}$ by the equation. At infinite embeddings $\max(1,|z|)\le\|P\|_1/|b|$. The contributions from $b$ cancel by the product formula.

## 4. Checking the constants

Here are the arithmetic details for both branches. Substitute $L\le1+r/2$ (equivalently $r+1\le2^{1+r/2}$ for integers $r\ge1$). Since $r=(s+d-1)/2$, expansion gives
$$
 E\le (1+C)E_0(s)+\rho E_1(s),\qquad
 J\le (1+C)J_0(s-2)+\rho J_1(s-2).
$$
Each row below gives $16(d+1)$ times the function in the left column. In the coefficient of $C$ we have simply used the constant term as an upper bound.

| Function | Numerator |
|---|---|
| $E_0(x)$ | $9x^2+(24d+38)x-d^2+16d+17$ |
| $E_1(x)$ | $4x^2+(8d+8)x-4d^2+4$ |
| $J_0(x)$ | $18x^2+(16d+116)x+30d^2+48d+146$ |
| $J_1(x)$ | $8x^2+32x+24d^2+16d+24$ |

For (5), $\eta^2/D$ decreases on the interval in question since $s\eta<d+2\eta\le2d-1$. It is at most $2d^2/s^2$ by using $\eta=d/s$. Both $E_i(x)/x^2$ decrease for $x\ge2d$ by differentiation. At $x=2d$ we have $E_0(2d)\le6d$ and $E_1(2d)\le2d$. This proves (2) for the first branch.

For (6), $J_i(x)$ increase and $J_i(x)/x^2$ decrease for $x>0$. Write $t=s-2$. For $t\le2d$ use $\eta\le1/2$ and for $t>2d$ use $\eta<d/t$. In both cases $\eta^2 J_i(t)\le J_i(2d)/4$. For $d\ge3$ the table gives $J_0(2d)\le12d$ and $J_1(2d)\le4d$, as needed. For $d=2$, $t$ is odd and at least three. At $t=3$ the pair $(J_0,J_1)$ is $(121/6,20/3)$, to be multiplied by at most $1/4$. For $t\ge5$ use the values at five, $(97/3,32/3)$, multiplied by at most $4/25$ by the decreasing ratios. Both give (2).

## 5. Prime squares

Take coprime integer characteristic roots $a,b$ with $|a|>|b|>0$ and let $W=\log|a|$. Use $K=\mathbb Q$, $F=1+X+\cdots+X^{p-1}$ and $z=\pm(b/a)^p$ for an odd prime $p$. The two signs correspond to indices $p^2$ and $2p^2$ respectively. After removing the square $a^{p(p-1)}$ the homogeneous cyclotomic factor is $F(z)$. Here $H=pW$. The gap $\eta$ is the distance from $1/2$ to the nearest $\log u/W$ for a unitary divisor $u$ of $|b|$, meaning $u>0$, $u\mid |b|$ and $\gcd(u,|b|/u)=1$. Indeed the finite weights use whole prime powers and including the real place replaces such a sum by the complement of another one. Reversing $a,b$ gives the same height and uses the unitary divisors of $|a|$.

If **either orientation gives $W\eta^2\ge3$**, both factors are nonsquares for every odd prime $p$, since $pW\eta^2>3(p-1)$. For all sufficiently large $p$ this yields witnesses by [the order argument](square-index.md). At small primes the issue of returning divisors remains.

For instance take $a=2^{42}3^9$ and $b=5^{14}$. We have $56<W<57$ and $28<\log b<35$. Both orientations allow a split strictly between one quarter and three quarters, so neither passes the earlier three-quarter test. In the reversed orientation the closest subset weight in bits before dividing by $W$ is 42, whence
$$
 W\eta^2=(42-W/2)^2/W>(27/2)^2/57>3.
$$
This illustrates the numerical threshold without claiming priority for this family.

The estimate also applies in the [twisted prime proof](twisted-prime.md) once $F(z)$ is known to be a square in the relevant field. An additional nonsquare multiplier, such as a returning prime, can violate the constant-term hypothesis.

Ian Doxsee used Astra 6.3 extensively. Independent mathematical review is pending. Run `python3 -B audit_height_gap.py` for the [arithmetic audit](audit_height_gap.py). Its checks are separate from the proof.
