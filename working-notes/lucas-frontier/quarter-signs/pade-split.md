# A square forces simultaneous factorizations near the square root

[Independent audit](audit-pade-split.py) · [Exact correction](squarefree-frontier.md) · [Earlier coefficient gaps](centered-gap.md)

**Paper proof.** For an ordinary square to survive, several small expressions in the coefficients must each split into two coprime factors of controlled size. This condition can fail even if each prime power is small, the two coefficient sizes $P^2,|Q|$ are comparable, and every test of the square modulo a prescribed finite list succeeds. The argument uses the possible local signs of a *single global square root*.

## 1. Deterministic test

Take admissible $P,Q$ and squarefree $n>30$ with at least two odd prime factors. Assume the [correction](squarefree-frontier.md#the-general-reduction) is one. Put $2k=\varphi(n)/2$, an even integer, and choose **any** integer $s\ge2$. Define
$$
 L=2sk,\quad J=2L-2k+1,\quad N=2L-k+2,\quad
 D=2^{2k}(32n^2)^J,\quad H=(2ND)^{4s},\quad C=2NH5^k.
$$

Use each of these pairs $(a,b)$ independently.

| $a$ | $b$ | Conditions |
|---|---|---|
| $Q$ | $P^2$ | always |
| $P^2$ | $Q$ | always |
| $P^2-Q$ | $Q$ | except $n=3p$ with $p$ prime |
| $P^2-2Q$ | $Q$ | always |
| $P^2-3Q$ | $Q$ | except $n=6p$ with $p$ prime |
| $P^2-4Q$ | $Q$ | always |

Write $M=\max(|a|,|b|)$. **If there is no witness, every applicable row with $M>C^2$ admits**
$$
 \boxed{\quad \frac{|a|}{\gcd(4,a)}=uv,\qquad
 u,v>0,\qquad (u,v)=1,\qquad
 \max(u,v)^J\le C M^L.\quad} \tag{1}
$$
In particular both factors must be smaller than $M^{s/(2s-1)}$, since $(L+1/2)/J<s/(2s-1)$. One row where the split is impossible proves a witness. Taking $s=3$ gives the exponent $3/5$. One may approach $1/2$ as closely as desired at the expense of a higher threshold.

For an immediate empty region, suppose the larger of $P^2,|Q|$ is a prime power and exceeds $\max(C^2,64)$ with $s=2$. The corresponding numerator is that prime power. Dividing by $\gcd(4,a)$ leaves at least $M/4>M^{2/3}$ and the factors must be coprime. Thus there is a witness. Section 4 gives an obstruction which needs **three** prime powers together.

## 2. The polynomial at each center

Write $\zeta$ for a primitive $n$th root, $c_j=2+\zeta^j+\zeta^{-j}$ once per unit class up to sign, and
$$
 A_n=\prod_j(P^2-c_jQ).
$$
Under failure $A_n$ is a **positive** square. Indeed [one square](squarefree-frontier.md#the-general-reduction) gives a positive square for a signed face $Y_p$. In the signed divisor product $\prod_{i\mid n} U_i$, pairing along $p$ removes an integer square to give $Y_p$. Alternatively factoring each $U_i$ into homogeneous cyclotomic factors leaves $A_n$ times a square since each proper factor occurs an even number of times. Thus $A_n$ is positive and an integer square.

For the first row take $F(T)=\prod_j(1-c_jT)$. For all other rows write $a=P^2-cQ$ with $0\le c\le4$ and take $F(T)=\prod_j(c+T-c_j)$. In each applicable row
$$
 A_n=b^{2k} F(a/b),\qquad F\in\mathbb Z[T],\quad F(0)=1.
$$
Integrality follows from Galois symmetry. At $c=0,4$ the constant terms are $\Phi_n(-1),\Phi_n(1)$ respectively, both one. At $c=1,3$ their absolute values are one outside the excluded indices by the [root-of-unity calculation](centered-gap.md#proof). Their residues modulo three agree respectively with those at $4,0$, fixing the sign. For $c=2$ the constant is $i^{-2k}\Phi_n(i)=1$. To see this, write $n=N_0$ or $2N_0$ with $N_0$ odd and $h=\omega(N_0)\ge2$. At $2N_0$ evaluate $\Phi_{N_0}(-i)$ instead. In the divisor product for $\Phi_{N_0}(i)$ a prime $1\bmod4$ pairs all factors to cancel, and then $4\mid 2k$. If all primes are $3\bmod4$, the product equals $((i-1)/(-i-1))^{\pm2^{h-1}}$. It equals $-1$ for $h=2$ and 1 otherwise, agreeing with $i^{2k}$ in either case.

Each $F$ has degree $2k$, simple roots and sum of absolute coefficients $\|F\|_1\le 5^{2k}$. Its factors normalized to have constant term one have slopes of absolute value at most $B=4n^2$. Indeed $|c-c_j|=|\tau-\zeta^j||\tau-\zeta^{-j}|$ with $\tau+\tau^{-1}=c-2$ of order at most six. Each distance is at least $4/(6n)$ by separation of roots of unity. For the first row use $c_j<4$.

## 3. The Padé approximation and the split

Put $S(T)=\sqrt{F(T)}$ with constant term one. The coefficient of $T^j$ has denominator dividing $4^j$ by the binomial series, since $4^r\binom{1/2}{r}$ is integral. Its absolute value is at most $2^{2k}(2B)^j$ by Cauchy's estimate on the circle of radius $1/(2B)$.

Choose integer polynomials $V,W$ of degrees at most $L,L-k$ respectively, not both zero, with every coefficient of absolute value at most $H$, such that
$$
                       V(T)-W(T)S(T)\equiv0\pmod{T^J}. \tag{2}
$$
Indeed there are $N$ unknowns and $J$ linear conditions. Multiply by $4^J$ to get an integer matrix bounded entrywise by $D$. The $(H+1)^N$ vectors in $\{0,\ldots,H\}^N$ have at most $(2NDH)^J$ images, since the range of each coordinate has length at most $NDH$. We have $H^{N-J}>(2ND)^J$ as $N-J=k+1$. Subtract two vectors with the same image.

The polynomial $R=V^2-FW^2$ is nonzero since $F$ has simple roots. It has $\|R\|_1<C^2$. All rows have $(a,b)=1$ and $ab\ne0$ by admissibility. Hence $R(a/b)\ne0$ by the rational root theorem when $M>C^2$, removing any initial power of $T$ first. If $A_n=y^2$, the two integers
$$
 Z_\pm=b^LV(a/b)\pm y b^{L-k}W(a/b)
$$
are both nonzero. Each has absolute value at most $C M^L$ by $|y|\le 5^k M^k$.

Now let $p^e$ exactly divide $a$, and put $e'=e$ for odd $p$, $e'=e-2$ for $p=2$. Ignore $e'\le0$. In $\mathbb Q_p$ the series $S(a/b)$ converges to a root of $F(a/b)$ since its $j$th term has valuation at least $je'$. Thus it equals **one of** $\pm y/b^k$. All coefficients below degree $J$ in (2) vanish, while every term of degree at least $J$ has valuation after substitution at least $Je'$. Hence $p^{Je'}$ divides the corresponding $Z_+$ or $Z_-$. Allocate the whole $p^{e'}$ to that sign. Taking products over distinct primes proves (1).

This explains the role of a variable denominator $W$. The number of coefficients is nearly twice the size exponent $L$, so the approximation order can approach $2L$. The [earlier Taylor polynomial](centered-gap.md#complementary-obstruction-from-a-large-prime-power) has only about half as many available coefficients.

## 4. A family invisible to any prescribed finite list

Fix an odd squarefree $n>30$ with at least two prime factors and $r(r+1)<n$ for every prime divisor $r$. Such indices include $105$ and every odd primorial starting there. The [rank inequality](squarefree-frontier.md#arbitrarily-many-primes) rules out any correction regardless of the coefficients.

Let $B_0$ be **any** positive integer, for example a common multiple of all moduli in a prescribed list. Set
$$
 P=2B_0\prod_{r\in\{2,3,5\}} r^{\lceil\log_r T\rceil},\qquad
 Q=3P^2/2+1,\qquad T\ge2.
$$
These coefficients are coprime with negative discriminant. The nonintegral $P^2/Q$ excludes a root-of-unity ratio. For every face $Y_p$ with $p\ge5$ dividing $n$, $Y_p\equiv1\pmod{B_0}$. Indeed the trace at every odd stride is zero modulo $B_0$, $Q\equiv1\pmod{B_0}$, and each quotient evaluated by the recurrence is $U_p(0,1)=(-1)^{(p-1)/2}$. The number of quotients is even. Also $A_n\equiv1\pmod{B_0}$.

Nevertheless the row $a=P^2$, $b=Q$, $s=3$ proves a witness for every sufficiently large $T$. The number $P^2/4$ has three distinct primary factors each at least $T^2$. Any coprime split places two of these together. One factor is at least $T^4$, whereas $M=Q\le 7200 B_0^2 T^6$. Thus $M^{3/5}<T^4$ once $T^2>(7200B_0^2)^3$. It suffices additionally to take $T^{6}>C^2$. Each individual primary factor is only $O_{B_0}(T^2)$, much smaller than $M^{1/2}$. This conclusion needs no bound on the prime factors of the other displacements.

## 5. Two corrected cases

There is a version when the correction is a prime $t$ at $n=3t$ or $6t$ with rank 3 or 6 respectively. Take $c=1,3$ respectively and **only** the row
$$
 a=(P^2-cQ)/t,\qquad b=Q.
$$
This is integral by the rank formulas at 3 and 6. Put $\epsilon=\pm1$ with $\epsilon t\equiv1\bmod3$. By the signed face criterion a failure gives $A_n=\epsilon t y^2$ for an integer $y$ (the face has residue one at three and differs from $A_n$ by a nonzero integer square). The new polynomial is
$$
 F(T)=\frac{\prod_j(c+tT-c_j)}{\epsilon t}.
$$
Its numerator constant has absolute value $t$ by the cyclotomic evaluation at a primitive third or sixth root, and is one modulo three by comparison to 4 or 0 as above. This gives constant term one and integral coefficients. Now $b^{2k}F(a/b)=y^2$. The same argument yields (1) with $D=2^{2k}(32tn^2)^J$ and $C=2NH(t+4)^k$, recomputing $H$ from this $D$. Indeed the slopes grow by $t$, while $\|F\|_1\le(t+4)^{2k}$. This extension is algebraic and is outside the numerical checks below.

## 6. Limits

The constants are deliberately conservative. A real survivor must admit the splits in (1), but such splits do not in turn give a square. Inputs of modest height, inputs with balanced primary factors in every applicable row and other corrections remain open to this method. It supplies no smaller uniform cutoff in the index.

## 7. Independent checks

Run `python3 -B audit-pade-split.py`. The script derives the binary forms by Möbius inversion of the polynomial Lucas recurrence. For four indices it computes Padé pairs by rational elimination and tests the two signs against separately lifted local roots in 110 cases, including powers of two. For §4 it takes $n=105$, $B_0=\operatorname{lcm}(1,\ldots,100)$ and a power of two $T$ with $T^6>C^2$. The 27,319-bit $P$ and 54,637-bit $Q$ pass every face test modulo every integer through 100. Direct integer evaluation and a square root check give a **positive nonsquare** of 1,311,281 bits for $A_{105}$. This audit uses no floating-point approximations.
