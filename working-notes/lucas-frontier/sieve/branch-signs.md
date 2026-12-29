# An arithmetic test for which local square roots can agree

**Proof draft for review.** Let $a>b>0$ be coprime integers. In the Lucas sequence with roots $a,b$, a witness at $n$ means a prime outside $(a-b)^2$ dividing $U_n=(a^n-b^n)/(a-b)$ to odd order and no earlier positive term.

**Example.** For $U_n=21^n-20^n$ the argument below gives a witness at **every**
$$
 n=2^j p^k,\qquad p\text{ odd prime},\quad j\ge0,\quad k\ge2.
$$
Neither the prime nor the exponent has to exceed any unspecified threshold. The same conclusion holds with roots $21,-20$. This is an example of the general criterion below, which does not assume a bound on the number of primes of either coefficient. No class-number input is required.

**Insight.** At every prime of the largest root a hypothetical square has two possible local signs. If all of these signs coincide, a truncated binomial series gives an elementary contradiction. The difficulty is a possible split between the signs. The identity
$$
 y^2=u^2-M v^2
$$
assigns a square class to each of $u+y,u-y$. Reduction at the coefficient primes imposes simultaneous binary linear equations on the assignments. They often force the signs to coincide even for nearly equal roots, where an unrestricted weight estimate is inconclusive.

![Prime assignments for roots 21 and 20 force 3 and 7 to have the same sign.](branch-signs.svg)

## 1. The test

Take coprime integers $a>|b|>0$ with $4\mid ab$ or $ab$ odd. Allow negative $b$. Let $p$ be an odd prime, $s\ge p$ an integer and choose $\rho\in\{1,-1\}$. Put
$$
 A=a^s,\quad B=\rho b^s,\quad Z=A+B,\quad M=AB,\quad
 h=(p-1)/2,\quad C=\frac{A^p-B^p}{A-B}.
$$

Assign a bit $x_q$ to each prime $q\mid ab$. A bit of one means that $q$ goes to the first of two factors. Define
$$
 d=\prod_{x_q=1}q^{v_q(|M|)},\qquad e=M/d,\qquad
 m_q=\begin{cases} e & x_q=1,\\ d & x_q=0.\end{cases}
$$
The sign of $M$ always goes to $e$. Set $\epsilon=1$ if $M$ is odd and $h$ odd, and $\epsilon=2$ otherwise. Keep an assignment only if
$$
 \begin{aligned}
 &(2/\epsilon)\,m_q Z^h\text{ is a square modulo }q
   &&(q\mid M,\ q\text{ odd}),\\
 &m_2 Z^h\equiv1\bmod8 &&(2\mid M).
 \end{aligned} \tag{1}
$$
The residues are units. These are linear equations in bits after applying quadratic characters. Indeed, the prime powers from $r\ne q$ in $m_q$ occur exactly when $x_q+x_r=1$ modulo two, and the sign of $M$ occurs to exponent $x_q$. At two use the two binary characters of $(\mathbb Z/8)^\times$. Only the parities of exponents in units matter. One may solve the system by binary elimination.

**Criterion.** If every retained assignment is constant on the primes of $a$, then $C$ is not a square. This includes an empty set of assignments. If in addition
$$
 p\nmid A-B\qquad\text{or}\qquad
 \big(4\mid M\text{ or } M\equiv3\bmod4\big), \tag{2}
$$
then some prime $\ell\ne p$ divides $C$ to odd order.

Apply this to $n=2^j p^k$, $k\ge2$, with
$$
 (s,\rho)=
 \begin{cases}
 (p^{k-1},+1) & j=0,\\
 (2^{j-1}p^{k-1},-1) & j\ge1 .
 \end{cases}
$$
Then $C=\Phi_n(a,b)$ by the cyclotomic identities. A prime $\ell\ne p$ as above is odd, since $C$ is odd. The reduced ratio $a/b$ has order exactly $n$ by cyclotomic reduction since $\ell\nmid n$. Thus $\ell$ is a witness, with the same valuation in $U_n$ as in $C$. Test (1) depends only on the parities of $h,s$, the sign $\rho$ and the roots. In (2), $p\nmid A-B$ may still depend on the actual index.

## 2. The two factors

Let $T_i=(A^i-B^i)/(A-B)$ and set $u=T_{h+1}$, $v=T_h$. The elementary addition identity gives
$$
 T_{2h+1}=u^2-Mv^2.
$$
Both $u,v$ are positive. They are coprime by backward recursion, since $T_i\equiv Z^{i-1}\bmod M$ for $i>0$ and $\gcd(Z,M)=1$.

Suppose $C=y^2$ with $y>0$. Then $y$ is odd, $\gcd(u,y)=1$ and
$$
 (u+y)(u-y)=M v^2.
$$
If $M$ is even then $u$ is odd. If $M$ is odd then $A,B$ are odd, so $u$ has the parity of $h+1$. Thus $\gcd(u+y,u-y)=\epsilon$. The two factors after dividing each by $\epsilon$ are coprime integers. Their product is $M$ times a rational square. Assign each odd $q\mid M$ to the unique factor it divides. For even $M$, assign two to the factor divisible by four before division by $\epsilon=2$. Such a unique choice exists since $v_2(M)\ge6$. Each remaining prime power outside $M$ has even exponent after division, while the exponents at primes of $M$ have the parities prescribed by $M$. Consequently
$$
 u+y=\epsilon d\, c_1^2,\qquad u-y=\epsilon e\, c_2^2 \tag{3}
$$
for nonzero rational $c_1,c_2$. They need not be integral at two. The sign is correct because $u+y>0$.

At odd $q\mid M$ the factor not assigned $q$ is congruent to $2u\bmod q$. As $u\equiv Z^h\bmod q$, equation (3) gives (1). If $M$ is even, the higher of the two valuations above two is at least five. The other factor divided by two is then congruent to $u\equiv Z^h\bmod8$, so (1) holds at two as well.

For odd $q\mid a$ we have $u\equiv B^h\bmod q$, so $y/B^h\equiv(-1)^{x_q}\bmod q$. For $2\mid a$ the same holds modulo four since $u\equiv B^h\bmod4$. Thus a retained assignment constant on the primes of $a$ yields **one sign** $\sigma$ for which $\sigma y/B^h$ reduces to 1 at every odd prime of $a$ and modulo four if $a$ is even.

## 3. Truncation with one sign

Write $c_i=\binom{2i}i/4^i$ for the coefficients of $(1-X)^{-1/2}$ and put
$$
 D=4^h\left(\sigma y-\sum_{i=0}^h c_i A^i B^{h-i}\right)\in\mathbb Z .
$$
We show
$$
 a^{s(h+1)}\mid 2D. \tag{4}
$$
At $q\mid a$, take $z=A/B$. The formal square root with constant term one of $1+X+\cdots+X^{p-1}$ has coefficients $c_i$ for $i<p$, since it equals $(1-X^p)^{1/2}(1-X)^{-1/2}$. Its coefficient in degree $i$ has denominator dividing $4^i$ by the binomial expansion. It converges at $z$ and equals $\sigma y/B^h$ by the congruences just proved. At two, $v_2(z)\ge6$ ensures the series is 1 modulo four. Thus every omitted term at odd $q$ gives the divisibility in (4). At two the first omitted coefficient $c_{h+1}$ costs at most one bit after multiplication by $4^h$, because the central binomial coefficient is even. From the next term on, the extra powers of $z$ absorb the cost of $4^{i-h}$ entirely. This proves (4).

Now put $w=B/A$ and
$$
 Y=y/A^h=\sqrt{1+w+\cdots+w^{2h}},\qquad
 R=\sum_{j=0}^h c_{h-j} w^j .
$$
We claim $Y>|R|$. For $h\le j\le 2h$ the coefficient of $w^j$ in $R^2$ equals 1 by the full convolution of the binomial series. For $0\le j<h$ the coefficients are strictly increasing up to the value 1 at $j=h$, since each existing term $c_{h-i} c_{h-j+i}$ increases when $j$ increases by one, and a new positive term enters. Thus $Y^2-R^2$ has positive, decreasing coefficients through degree $h-1$ and vanishes in all higher degrees. At negative $w$ use the alternating sum with $|w|<1$, and at positive $w$ positivity suffices.

Hence $D\ne0$. Since $a\ge3$ by the assumptions, (4) implies
$$
 (3/2)^p\le a^s/(2\cdot4^h)\le|\sigma Y-R|
 \le\sqrt p+\sum_{i=0}^h c_i .
$$
For $p=3$ the upper bound is $\sqrt3+3/2<27/8$. For $p\ge5$ use $\sqrt p+(p+1)/2<(3/2)^p$, by checking 5 and comparing growth. This proves nonsquareness.

## 4. A possible old prime

A prime $p\mid C$ requires $A\equiv B\bmod p$ by Frobenius. Its valuation is exactly one by the binomial expansion of $(B+(A-B))^p-B^p$. Thus if (2) holds and no other prime occurs to odd order, we need only rule out $T_p=p y^2$ when $4\mid M$ or $M\equiv3\bmod4$.

For those two cases every odd positive $i$ gives $T_i\equiv1\bmod4$ by the recurrence $T_{i+2}=Z T_{i+1}-M T_i$. Indeed if $4\mid M$, $Z$ is odd and $T_i\equiv Z^{i-1}$ modulo four. Otherwise $Z$ is even, every even-indexed term is even and $T_{i+2}\equiv T_i\bmod4$ for odd $i$.

For positive odd coprime $r,d$ the Jacobi symbol $(T_r/T_d)$ equals 1. To see this without any cancellation of nonunits, put $g=B/A$. The geometric sum of length $d$ vanishes modulo $T_d$, hence $g^d=1$ there. Consequently shifting $r$ by $2d$ multiplies $T_r$ by the unit square $A^{2d}$. Negating it multiplies by $-M^{-r}$. Here $M^d=(A^d)^2\bmod T_d$, making $M$ a square unit as $d$ is odd. The minus sign has symbol one since $T_d\equiv1\bmod4$. Quadratic reciprocity permits exchanging the two indices without a sign. Reducing the larger to its least absolute residue modulo twice the smaller and exchanging gives descent to index 1. This is the relevant special case of [Granville's symbol identities, §6](https://arxiv.org/abs/1212.6306).

Choose $r$ odd and a nonsquare modulo $p$. If $T_p=p y^2$, then $T_r\equiv r A^{r-1}\bmod p$ forces $(T_r/T_p)=-1$, a contradiction. This proves the criterion.

## 5. Examples

For $a=21$, $b=20$ and $j=0$, the assignments passing (1) give the following positive products $D_x=\prod_{x_q=1}q^{v_q(420)}$. This display records the assignment without raising it to $s$.

| Parity of $h$ | Possible $D_x$ |
|---|---|
| Even | $1,4,105,420$ |
| Odd | $5,20,21,84$ |

Each row keeps the primes 3 and 7 together. For $j=1$ the only products are $1$ for even $h$ and $21$ for odd $h$. Interchanging $b$ with $-b$ swaps these two cases.

For $j\ge2$, $s$ is even and $M<0$ is minus a square. At either $q=3,7$, $Z\equiv-b^s\bmod q$ is a negative square. Also $m_q$ is a square times $(-1)^{x_q}$. Thus (1) forces $x_q\equiv h\bmod2$ at both primes. Condition (2) always holds as $4\mid M$. This proves the example.

In fact for $4\mid ab$ and $j\ge2$ this proof only needs **all odd primes of $a$ to be 3 modulo four**. If $2\mid a$, then $Z\equiv-1\bmod8$ and $m_2\equiv(-1)^{x_2}\bmod8$, giving the same equality at two.

## Scope

The full test can fail when an assignment splits the prime factors of $a$. It gives no general conclusion for $pq$ with distinct odd primes. It uses the high power $s\ge p$ in (4) and the subsequent size comparison. The [two-ended height estimate](reciprocal.md) takes a different route. For $a=21,b=20$ its two distances from balance are approximately $0.139$ and $0.028$, so its sufficient test (3) does not pass.

Run [the audit](audit_branch_signs.py) with Python 3. It independently lifts the chosen branch by Newton iteration in 11,880 examples, checks 9,817 nonsquare predictions and tests the off-index conclusion 9,272 times. This proof draft needs independent review and has no Lean formalization. No priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the research, checks and exposition.
