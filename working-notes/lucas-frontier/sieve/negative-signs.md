# Negative products and a forced choice at every small prime

**Proof draft for independent review.** Take coprime integers $P>0$, $Q<0$ with $4\mid Q$ or $P$ even. Let $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness is a prime outside $P^2-4Q$ dividing a term to odd order at its first positive index of appearance.

**Power-of-two family.** Suppose
$$
 Q=-2^b,\qquad b\ge2,\qquad P-Q\not\equiv-1\pmod8 .
$$
Then **every $p^k$ with $p$ odd prime and $k\ge2$ has a witness**. For example take $P=1,Q=-4$, or the infinite family $P=2^b+1,Q=-2^b$. This does not require rational characteristic roots.

**Odd-prime family.** Suppose $P$ is even, $Q=-q^b$ for an odd prime $q\equiv3\bmod4$, $b\ge1$, and $(2P/q)=1$ in Legendre notation. The same conclusion holds provided
$$
 p\nmid P^2-4Q\quad\text{or}\quad b\text{ is even}.
$$

The problem with using only the sizes of the roots is visible when $P=2^b+1,Q=-2^b$. As $b$ grows, the dominant root approaches $2^b+2$ up to an error tending to zero. A finite place can then have almost exactly half the total weight in the [height argument](reciprocal.md). The sign at that place matters. We use the negative sign of $Q$ to prove it has to agree with the sign at infinity.

![A positive square root must match the binomial expansion at the real place and at two.](negative-signs.svg)

## 1. The assignment test for arbitrary negative products

Write $\alpha>|\beta|$ for the roots, with $\beta<0$. We have $\alpha>2$ since either $|Q|\ge4$ or $P\ge2$. For $p,k$ as above put
$$
 s=p^{k-1},\quad h=(p-1)/2,\quad A=\alpha^s,\quad B=\beta^s,
 \quad Z=A+B,\quad M=AB=Q^s.
$$
The integers $Z,M$ are coprime since $Z\equiv P^s$ at every prime of $Q$. Let $T_i=(A^i-B^i)/(A-B)$.

Run [the assignment test (1)](branch-signs.md#1-the-test), now at the primes of $Q$. Explicitly, choose one bit $x_q$ at every such prime, and set
$$
 d=\prod_{x_q=1}q^{v_q(|M|)},\quad e=M/d,\quad
 m_q=\begin{cases} e & x_q=1,\\ d & x_q=0.\end{cases}
$$
Let $\epsilon=1$ when $Q,h$ are both odd, and $\epsilon=2$ otherwise. Retain a choice only if
$$
 \begin{aligned}
 &(2/\epsilon)m_q Z^h\text{ is a square modulo }q
   &&(q\mid Q,\ q\text{ odd}),\\
 &m_2 Z^h\equiv1\bmod8 &&(2\mid Q).
 \end{aligned} \tag{1}
$$

**Criterion.** If every retained choice is zero at all primes, including the case where none survives, then $C=T_p=\Phi_{p^k}(\alpha,\beta)$ is not a square. Given also
$$
 p\nmid P^2-4Q\quad\text{or}\quad
 4\mid Q\quad\text{or}\quad Q\equiv3\bmod4, \tag{2}
$$
there is a witness at $p^k$.

In the power-of-two family, $m_2=-1$ when $x_2=1$. We have $Z\equiv P-Q\bmod8$. Indeed the trace polynomial starts with $P^s-s Q P^{s-2}$ for $s\ge3$ by the recurrence, and all the higher powers of $Q$ vanish modulo eight. Thus $x_2=1$ cannot pass (1), whether $h$ is even or odd. In the odd-prime family, $x_q=1$ would give $m_q=-1$, a nonsquare modulo $q$. For even $h$ the other factors in (1) are squares, and for odd $h$ use $Z\equiv P^s\bmod q$ and the hypothesis on $2P$. This proves both statements from the criterion.

## 2. Agreeing at all places

Suppose $C=y^2$, $y>0$. The proof of [the two-factor identity](branch-signs.md#2-the-two-factors) applies to the integers $T_i$ since $T_1=1$, $T_2=Z$ and $T_{i+2}=ZT_{i+1}-MT_i$. In particular for odd $M$, $Z$ is even, so $T_i$ has the parity of $i$ even when the original roots are irrational. Put $u=T_{h+1}$ and $v=T_h$. Then
$$
 (u+y)(u-y)=M v^2
$$
and assigning primes as in that proof gives a retained choice. It must be zero everywhere. Thus $y\equiv u\bmod q$ at every odd prime of $Q$, and $y\equiv u\bmod4$ when $Q$ is even.

Let $c_i=\binom{2i}i/4^i$ and define
$$
 D(A,B)=4^h\left(y-\sum_{i=0}^h c_i A^{h-i}B^i\right),\qquad N=D(A,B)D(B,A).
$$
Here $N$ is an integer by symmetry. At each $q\mid Q$ the original roots belong to $\mathbb Q_q$, since $X^2-PX+Q$ has distinct roots modulo $q$. Exactly one is a unit. Order them locally so $A$ is a unit and $v_q(B)=v_q(M)$. Then $u\equiv A^h$ modulo $q$ (modulo four at two). As in [the truncation proof](branch-signs.md#3-truncation-with-one-sign), $y/A^h$ matches the series for the square root of $1+\cdots+X^{p-1}$ at $X=B/A$ with constant term one. Consequently
$$
 |M|^{h+1}\mid 2N .
$$
Indeed at each such place the first $D$ has the required valuation up to the possible loss of one bit at two, and the second is integral. The product lets the order of the roots vary with the place.

At infinity restore $A>0>B$, $x=-B/A\in(0,1)$. Write
$$
 Y=\frac{y}{A^h}=\frac{\sqrt{1+x^p}}{\sqrt{1+x}}\le1.
$$
Subtracting $(1+x)^{-1/2}$ first and then using the alternating series bound gives
$$
 \left|Y-\sum_{i=0}^h c_i(-x)^i\right|
 \le \tfrac12 x^p+c_{h+1}x^{h+1}\le x^{h+1}.
$$
The reversed truncation has absolute value strictly below $Y$ by [the coefficient comparison](branch-signs.md#3-truncation-with-one-sign). The forward truncation cannot equal $Y$ either. Indeed
$$
 1+w+\cdots+w^{2h}-\left(\sum_{i=0}^h c_i w^i\right)^2
$$
has positive, increasing coefficients in degrees $h+1$ through $2h$ and all other coefficients zero, by reversing that comparison. If $A,B$ are irrational, vanishing at $w=-x$ would imply vanishing at $1/w$ by conjugation, contradicted by the reversed comparison. If $A,B$ are rational then $\alpha,\beta$ are rational as well since conjugate distinct real roots remain distinct under odd powers. In this case the integral-root argument applies directly with $a=\alpha$, $b=\beta$ and common assignment zero, so the square has already been excluded.

Thus in the remaining irrational case $N\ne0$. Combining the two bounds gives
$$
 |M|^{h+1}\le2|N|<4\cdot16^h A^{2h}x^{h+1}
   =\frac{2^{2p}}{\alpha^{2s}}|M|^{h+1},
$$
impossible since $s\ge p$ and $\alpha>2$.

## 3. From a nonsquare to a witness

The integer $C$ is positive and odd. A prime $\ell\ne p$ dividing $C$ avoids $Q$, and the ratio $\alpha/\beta$ has order $p^k$ in the residue field at $\ell$ by cyclotomic reduction. Thus $\ell$ is outside the discriminant and divides no earlier positive term. Its valuation agrees in $C$ and $U_{p^k}$. If no witness exists we must have $C=p y^2$ since a square is excluded. In characteristic $p$ the quotient polynomial defining $T_p$ reduces to $(A-B)^{p-1}$, so the roots coincide there and $p\mid P^2-4Q$.

The remaining alternatives in (2) give $4\mid M$ or $M\equiv3\bmod4$. Use [the odd-index Jacobi argument](branch-signs.md#4-a-possible-old-prime) for $T_i$. The same reductions hold in the integral root ring with $M$ inverted, then descend to the rational integers. In particular the claim that $M$ is a square modulo $T_d$ for odd $d$ still holds because $A^d\equiv B^d\bmod T_d$ equals the rational residue $(A^d+B^d)/2$ there. At $p$ the common nonzero root $A=B$ equals $Z/2$ in the residue field. Hence $T_r\equiv r(Z/2)^{r-1}\bmod p$ for odd $r$, giving the same contradiction on choosing $r$ a nonsquare modulo $p$.

### Positive $Q$ and the first power of $p$

Retain coprimality, $P>0$, $\Delta>0$ and the parity requirement, but now take $Q>0$. In this paragraph $k\ge1$ and $s=p^{k-1}$, so the stride may be one. The old-prime exclusion in §3 is unchanged under (2). The two-factor identity alone gives additional obstructions.

* Suppose $Q=q^b$ is a power of an odd prime, $P$ is even and $(2P/q)=-1$. Then every $p^k$ with $p\equiv3\bmod4$ and (2) has a witness. Indeed $h$ is odd and $\epsilon=1$. If $C=y^2$ then $u+y,u-y$ are positive coprime integers and the factor not divisible by $q$ is a square. It reduces to $2u\equiv2P^{sh}\bmod q$, impossible.
* Suppose $Q=2^b$, $b\ge2$. If a witness is absent, then $C=y^2$. In this case $u,v,y$ are all odd by the recurrence, and $(u+y)/2,(u-y)/2$ are positive coprime integers summing to $u$. Their product is $2^{bs-2}v^2$. For $bs=2$ this is impossible since both would be odd. Otherwise one is an odd square and the other is $2^{bs-2}$ times an odd square. Hence
$$
 Z^h\equiv u\equiv1+2^{bs-2}\pmod8\quad(bs\ge3).
$$
Here $Z=P$ when $s=1$ and $Z\equiv P-Q\bmod8$ when $s>1$. In particular **all odd primes** have witnesses when $Q=8$ and $P\not\equiv3\bmod8$, or when $Q=16$ and $P\not\equiv5\bmod8$. For every $b\ge2$, all powers $p^k$ with $k\ge2$, $p\equiv3\bmod4$ have witnesses when $P-Q\not\equiv1\bmod8$.

The no-assignment arguments in this paragraph do not require the archimedean bound in §2.


## 4. A twist for even indices

The same method can also work with **positive** $Q$ at even indices. Here the two possible Jacobi signs have to be handled separately from the two square roots. Use the following sufficient conditions, which are convenient to check and not claimed necessary.

Take coprime integers $P>0,Q\ne0$ with $\Delta=P^2-4Q>0$. Require one of the two lines below. The last column refers to the primes $r$ occurring to **odd** exponent in $\Delta$.

| Coefficients | Odd primes $q\mid Q$ | Condition on each $r$ |
|---|---|---|
| $4\mid Q$ | $q\equiv3\bmod4$ | $r\equiv1\bmod8$ and $(r/q)=1$ at each such $q$ |
| $P$ even, $Q$ odd | $q\equiv7\bmod8$ | $(r/q)=1$ at each such $q$ |

Then there is a witness at every $n=2^j p^k$ for $p$ an odd prime, $j\ge2$, $k\ge2$. For $j=1$ the conclusion holds also if $Q$ is a positive square or $Q=2^b$, $b\ge2$, subject to the same table. In particular $P=9,Q=8$ has $\Delta=49$ and $P=7,Q=8$ has $\Delta=17$, so the conclusion applies at all these even indices in both examples.

Take $\alpha>|\beta|$ and now put
$$
 s=2^{j-1}p^{k-1},\quad A=\alpha^s,\quad B=-\beta^s,\quad
 M=AB,\quad Z=A+B,\quad L=A-B .
$$
Thus $A>0>B$ since $s$ is even or $Q>0$. We have $\alpha>2$ as before for $Q<0$, and for $Q>0$ by $P>2\sqrt Q$ with $P$ even or $Q\ge4$. Also $L$ is a rational integer, while $Z=\sqrt\Delta U_s$. The quotient $C=T_p$ is again the desired homogeneous cyclotomic factor. The polynomials $T_i$ in $Z,M$ have integer values for odd $i$. In our setting these values are odd and $C>0$.

### Getting the same sign at every prime of $Q$

Suppose $C=y^2$ with $y>0$. Use $h=(p-1)/2$ as before. We need rational integers $u,Y$ for a factorization, despite $Z$ typically being irrational. Define $S_i=A^i+B^i$. Then put
$$
 (u,Y,v)=
 \begin{cases}
 (T_{h+1},y,T_h) & h\text{ even},\\
 (S_{h+1},Ly,S_h) & h\text{ odd}.
 \end{cases}
$$
This switch is possible because $S_{h+1}^2-MS_h^2=L^2 T_p$. Now $u,Y$ are positive integers, $v$ is $Z$ times a rational integer by the recurrence, and
$$
 (u+Y)(u-Y)=M v^2.
$$
No odd prime divides both factors. Otherwise it divides $u,Y$. It cannot divide $Q$ since $u$ is a unit there, as one of $A,B$ is a unit and the other vanishes after reduction. At other odd primes this would make $u,v$ vanish together in the residue field, impossible by backward recursion to $T_1=1$ or $S_0=2$.

If $4\mid Q$, both $u,Y$ are odd, and $v_2(M)\ge6$. Therefore one of $u+Y,u-Y$ has valuation one and the other valuation at least five. Assign $q\mid Q$ to $u+Y$ when it divides that factor at odd $q$, or when the higher valuation is there at two. We will prove that **no prime of $Q$ is assigned to $u+Y$**.

When $4\mid Q$, divide both factors by two. They are coprime and $M v^2/4$ is $M\Delta$ times a rational square. If $q\mid Q$ is assigned to $u+Y$, then $(u-Y)/2$ is a negative integer of square class supported only on primes of $M\Delta$ different from $q$. Only primes occurring to odd order in $M\Delta$ can appear in this class. Since $M$ is minus a square or the negative of a positive power of two, the only possible contribution from $M$ is two, and that only when $Q=2^b$. Thus at an assigned odd $q$ the number $(u-Y)/2$ is a negative square modulo $q$ by the table. But it reduces to $u$, a nonzero square, because $u$ reduces to the $h$th power of the unit root if $h$ is even and to its $(h+1)$st power if $h$ is odd. The unit root lies in $\mathbb F_q$ since it is a signed power of $P$ there. This contradicts $q\equiv3\bmod4$. At an assigned two the same negative square class gives $(u-Y)/2\equiv-1\bmod8$, whereas $(u-Y)/2\equiv u\equiv1\bmod8$ by the even exponent of the unit root in $\mathbb Q_2$.

When $P$ is even and $Q$ odd, only the odd parts are needed. The square class of $u-Y$ is again negative with its odd prime support from the odd exponents of $M\Delta$. Here $M$ is minus a square and two is a square at each $q\mid Q$ by $q\equiv7\bmod8$. If $q$ is assigned to $u+Y$, then $u-Y$ is a negative square modulo $q$ by the table, contradicting $u-Y\equiv2u$ as before.

Consequently at each prime of $Q$ we have $Y\equiv u$, modulo the prime at odd places or modulo four at two. We may replace $(A,B)$ by $(-B,-A)$ to put the unit first since this preserves $L,u,Y$ and $M$. This gives $y\equiv A^h$ in the same modulus, dividing by $L\equiv A$ in the odd-$h$ case. Repeat §2 with
$$
 N=D(A,B)D(-B,-A).
$$
This is integral by conjugation. It again satisfies $|M|^{h+1}\mid 2N$. At infinity only the sign of the reversed truncation may change, so all bounds are unchanged. For irrational roots, $N\ne0$ follows by conjugation since the reversed factor cannot vanish. For integral roots use [the truncation proof](branch-signs.md#3-truncation-with-one-sign) directly with the sign $(-1)^h$ at the primes of $\alpha$ as $y\equiv(-B)^h$ there. Thus a square is impossible.

### Excluding the old prime in the twist

The Jacobi argument in §3 still applies with one change. For odd $d$, $T_d\equiv1\bmod4$ since $Z^2\equiv1\bmod4$ when $4\mid Q$, and otherwise $4\mid Z^2$ and $M\equiv3\bmod4$. This follows by the odd-index recursion $T_{d+4}=(Z^2-2M)T_{d+2}-M^2T_d$, starting at $T_1=1$ and $T_3=Z^2-M$.

Instead of using $A^d$ as a rational residue, observe that the Jacobi symbol $(M/T_d)$ is one. This holds if $M$ is minus a square. The only other case is $Q=2^b$ with odd $b\ge3$ and $j=1$, when $Z^2=L^2+4M\equiv1\bmod8$, so $T_d\equiv1\bmod8$ as well. Thus the shift multiplier $A^{2d}\equiv M^d\bmod T_d$ and the reflection multiplier $-M^{-r}$ have symbol one. The same descent proves $(T_r/T_p)=1$. A failure would imply $T_p=p y^2$ with $A=B$ after reduction at $p$. Choose $r\equiv1\bmod4$ a nonsquare modulo $p$. Then $T_r\equiv rM^{(r-1)/2}\bmod p$, giving the contradiction. This completes the even-index proof.


## Limitations and checks

This criterion does not handle general positive $Q$ or arbitrary assignments for negative $Q$. It uses $s\ge p$ and gives no conclusion for products $pq$ of distinct primes. Run [the audit](audit_negative_signs.py) with Python 3 beside [the assignment audit](audit_branch_signs.py). It checks 4,806 negative-product nonsquare predictions, including 4,536 off-index checks, then 4,752 additional positive-product and 10,110 even-index off-index checks by ordinary recurrence arithmetic. The proof draft has no Lean verification and makes no priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, checks and exposition.
