# A quarter interval and a lift at five

**Proof draft for review.** Let $P,Q$ be coprime integers with $4\mid P$, $Q$ an odd square and $P^2>4Q$. Write $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. Then **at every odd prime power $p^a>3$** some prime $\ell\nmid P^2-4Q$ first divides $U$ there and does so to odd order. In particular this covers every odd prime square. The result does not address products of distinct odd primes.

[Granville, Corollary 6.4](https://arxiv.org/abs/1212.6306) already rules out an ordinary square in the Lucas cyclotomic factor here, since his $c=-Q$ is $3\bmod4$. For a prime power one must also rule out $p$ times a square when $p$ divides the discriminant. The proof below handles both alternatives and works directly with the auxiliary Lehmer sequence.

The idea is to test at auxiliary indices $r$. As in the [even-product argument](lehmer-even.md), inserting intermediate terms restores information lost at ordinary Lucas terms. This time the Jacobi symbol counts points under a line on the first quarter of an interval. If the desired prime were missing, reciprocity would force a signed version of $p$ to look like $1$, $8$ or $-8$ modulo 105. The tests at $5^k$ and its multiples force agreement to every power of five. No prime can do this.

![A candidate passes modulo five but cannot keep any nonzero next digit.](quarter-lift.svg)

## 1. Work with odd Lehmer terms

Use the [definitions and order argument](lehmer-even.md#1-the-stronger-statement) with the following changed hypotheses
$$
 A>0,\qquad B=A-4t>0,\qquad (A,t)=1,\qquad A\equiv2\bmod4,\quad t\text{ odd}.
$$
Thus $\theta,\psi=(\sqrt A\pm\sqrt B)/2$, and $W_j=(\theta^j-\psi^j)/(\theta-\psi)$ at odd $j$. They are positive odd integers by the two-step recurrence in that note. We will prove that for $n=p^a>3$ odd,
$$
 C_n=W_n/W_{n/p}
$$
has a prime $\ell\ne p$ of odd valuation. Such a prime misses $tAB$ and the ratio $g=\psi/\theta$ has order $n$ at it. Indeed $W_j\equiv A^{(j-1)/2}\bmod |t|$ and $C_n=\Phi_n(\theta,\psi)$, so reduction gives the order directly.

This suffices for the Lucas statement. Make $P$ positive by changing alternating signs, and take $t^2=Q$, $A=P+2t$. Then $P^2-4Q=AB$, $U_n=W_{2n}$ and $g^2$ still has order $n$ since $n$ is odd. The extra factor $(\theta^n+\psi^n)/(\theta+\psi)$ in $U_n/W_n$ is a unit there, since $g^n=1$ and $\ell$ is odd.

It suffices to treat $n=p\ge5$ and $n=9$. For $n=p^a$ write $n=km$ with $m=p$ or $9$ as applicable. Use the roots $\theta^k,\psi^k$, whose new parameters are
$$
 A'=(\theta^k+\psi^k)^2,\qquad B'=B W_k^2,\qquad t'=t^k .
$$
Here $A'=B'+4t'\equiv2\bmod4$ and $A'\equiv A^k\bmod |t|$ by the recurrence. Both $A',B'$ are positive. The new cyclotomic value at $m$ is exactly $C_n$, by cancellation in the quotient. This reduction is why the exponent can be arbitrary.

## 2. Reciprocity on a quarter interval

For positive odd $d$ put $D=(d-1)/2$, $m(d)=\lfloor d/4\rfloor\bmod2$ and $F_d=t^{-D}W_d$. Write $\lambda_d(x)$ for the bit of the Jacobi symbol $(x/d)$ on units, zero for $+1$. For integers $x$ put
$$
 J(x,d)=\sum_{1\le j<d/4}\left\lfloor\frac{xj}{d}\right\rfloor\bmod2.
$$
For coprime positive odd $r,d$ we claim
$$
 \lambda_{W_d}(F_r)=J(r,d)+e\lambda_d(r),\qquad e=[t\equiv3\bmod4]. \tag{1}
$$
The symbol on rational residues uses the inverse of the denominator. The terms are units since a common prime would give $g^r=g^d=1$ in the residue field and then the geometric sums would reduce to $r,d$.

As $W_{j+4}\equiv-W_j\bmod4$ with $W_1=1$ and $W_3\equiv t\bmod4$, the sign bit for $W_d$ modulo four is $w_d=m(d)+eD$. Hence
$$
 \lambda_{W_d}(t)=e w_d+D\lambda_{|t|}(A)
$$
by reciprocity, also for negative $t$. With $R=(r-1)/2$, exchanging $r,d$ on the left of (1) gives the difference
$$
 w_r w_d+Re w_d+De w_r=m(r)m(d)+eRD .
$$
This is the difference on the right too. In the rectangle $1\le i<r/4$, $1\le j<d/4$ the line $di=rj$ misses every lattice point, and the two floor sums count the two sides.

Both sides of (1) are periodic modulo $2d$ in $r$ and change by $w_d$ upon reflection. For the left use $F_r=g^{-R}(1+\cdots+g^{r-1})$ and $g^d=1$ modulo $W_d$ as in the [even-product proof](lehmer-even.md#2-the-extra-test). For the right each floor changes parity upon negation. Reduce the larger variable to its absolute least residue modulo twice the smaller and exchange variables until reaching 1. This proves (1).

## 3. Force one small residue

If the desired prime is absent then $C_n=p^b z^2$ with $b=0$ or $1$. In the latter case $g=1$ modulo a prime above $p$ and $F_r\equiv r\bmod p$. Taking the Jacobi symbol against $C_n$ in (1) therefore gives, for every positive odd $r$ prime to $p$,
$$
 J(r,n)+J(r,n/p)=E\lambda_p(r),\qquad E=b+e\bmod2. \tag{2}
$$
At $n=9$ use $r=7$ and at $n=5,7$ use $r=9$. Each time the left side is one and the right zero.

Now $n=p>7$. Reflection of $r$ in (2) gives $m(p)=E[(p-1)/2\bmod2]$. Put $y=(-1)^{m(p)}p$. The rectangle identity and quadratic reciprocity give
$$
 J(y,r)=E\lambda_r(y). \tag{3}
$$
The sign of $y$ absorbs both reciprocity corrections. First take all $r\mid105$. Among the 48 odd units modulo 210 the following survive.

| $E$ | $y\bmod210$ | Representative $c$ modulo 105 |
|---|---|---|
| 0 | 1, 113 | $1,8$ |
| 1 | 1, 97 | $1,-8$ |

## 4. Lift one digit at a time

Take $v\ge1$ with $y\equiv c\bmod 5^v$ and write $y\equiv c+a5^v\bmod 5^{v+1}$, $0\le a<5$. Use (3) at $r=5M$, $M=d5^v$ for $d=1,3,7,21$. Choose $0\le b<10$ with $db\equiv a\bmod5$ and $c+b$ odd. Then $y\equiv c+bM\bmod 2r$ since $y\equiv c\bmod d$. Each entry below lists the allowed digits $a$ for one test.

| $c$ | $v$ | $d=1$ | $d=3$ | $d=7$ | $d=21$ |
|---|---|---|---|---|---|
| 1 | odd | 02 | 0123 | 01 | 0134 |
| 1 | even | 0134 | 04 | 0234 | 02 |
| 8 | odd | 04 | 0124 | 02 | 0123 |
| 8 | even | 0123 | 03 | 0134 | 04 |
| $-8$ | odd | 01 | 0134 | 03 | 0234 |
| $-8$ | even | 0234 | 02 | 0124 | 01 |

Here is why this small calculation suffices for all $v$. The right side only uses $c$ modulo the primes of $5d$ and the parity of $v$. In the sum on the left the summand is
$$
 \left\lfloor\frac{bj+\lfloor cj/M\rfloor}{5}\right\rfloor\bmod2
 \quad(1\le j<5M/4).
$$
On an interval where $\lfloor cj/M\rfloor$ is fixed it has period ten in $j$. The endpoints are multiples of $M/8$, including the cutoff. Increasing $M$ by 160 shifts each endpoint by a multiple of twenty, so the counts in each class modulo ten change by even numbers. Since $5^{v+8}\equiv5^v\bmod160$ for $v\ge1$, one may check $v=1,\ldots,8$ directly.

The intersection in each row is $\{0\}$. Thus $5^v\mid y-c$ for every $v$, impossible since $|y|=p>7$ is prime.

## Verification

The [table script](audit_quarter_lift.py) computes the two tables from the definitions, with the full residue period before collapsing equal rows. Its separate recurrence check covers 15,380 Lehmer prime-power instances for both signs of $t$. This proof draft has no Lean verification. For context see [Granville, §7](https://arxiv.org/abs/1212.6306) and A. Rotkiewicz, *Applications of Jacobi's symbol to Lehmer's numbers*, Acta Arith. 42 (1983), 163–187. We have not determined the overlap with prior Lehmer results and make no priority claim.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof, exposition and checks.
