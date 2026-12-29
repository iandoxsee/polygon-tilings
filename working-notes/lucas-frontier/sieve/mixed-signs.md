# Matching the signs for arbitrarily many index primes

**Proof draft.** Take coprime integers $P>0,Q\ne0$ with $\Delta=P^2-4Q>0$. Set $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness at $n$ is a prime $\ell\nmid\Delta$ dividing $U_n$ to odd order and none of the earlier positive terms.

**Odd-index result.** Suppose either

* $Q=-2^b$ with $b\ge2$, or
* $Q=-a^2$, $a>0$, with every odd prime of $a$ congruent to $3\bmod4$. Require $P$ even if $a$ is odd.

Let $n$ be odd with at least two distinct prime factors, $m=\operatorname{rad}(n)$ the product of those primes and $s=n/m$. There is a witness whenever
$$
 s\ge\varphi(m)/2. \tag{1}
$$
There is no unspecified lower cutoff. In particular this includes **all odd squareful indices with at least two distinct prime factors**, as well as indices with some primes occurring just once. For example at $n=75=3\cdot5^2$ we have $s=5$ and $\varphi(15)/2=4$.

![At index 75 the sign test gives a stronger lower bound on an integer than the real approximation allows.](mixed-signs.svg)

For comparison, [the earlier large-repetition bound](balanced-pade.md) has a sequence-dependent constant in place of $1/2$ and applies to general real roots. The improvement here comes from determining the signs at every prime of $Q$. We extend the [prime-power factorization](negative-signs.md) to a whole cyclotomic factor. A single Taylor polynomial then suffices. Section 4 gives a more precise test, including some cases of $pq$, without a claim for general $pq$.

## 1. A common setup, including even indices

For odd $n$ use the notation just given. For even $n$ write $n=2^j m t$ with $mt$ odd, $m=\operatorname{rad}(mt)$ having at least two prime factors, and put $s=2^{j-1}t$. Require $j\ge2$ or $Q>0$. The even-index assertion uses the following coefficient assumptions in place of the odd-index list.

* Require $4\mid Q$ or $P$ even. If $j=1$, require $Q$ a positive square or $Q=2^b$ with $b\ge2$.
* Each odd prime $q\mid Q$ must be $3\bmod4$ when $Q$ is even, and $7\bmod8$ when $Q$ is odd.
* Each prime occurring to odd exponent in $\Delta$ must be a square modulo every odd $q\mid Q$, and also $1\bmod8$ when $Q$ is even.

Under these assumptions **(1) again suffices**. For example $(P,Q)=(7,8)$ has $\Delta=17$. The test includes $2^j\cdot 15$ for every $j\ge3$.

Write $\alpha>|\beta|$ for the two characteristic roots and set
$$
 A=\alpha^s,\quad B=\begin{cases}\beta^s& n\text{ odd},\\-\beta^s&n\text{ even},\end{cases}
 \qquad Z=A+B,\quad D=Z^2,\quad M=AB.
$$
Thus $A>0>B$, $Z>0$ and $M=-|Q|^s$. We have $D\in\mathbb Z$ coprime to $Q$. Indeed $Z$ is the trace in the odd case and $\sqrt\Delta U_s$ in the even case. At every prime of $Q$, one root is a unit and the other vanishes upon reduction. In particular $D$ is a square unit locally there, since the roots split by Hensel's lemma. If $P$ is even then $D$ is even by the trace recurrence or $4\mid\Delta$.

Put $\varphi(m)=4r$, so $r\ge2$. We first use (1), and specify the weaker size assumptions in §4. The cyclotomic identities give
$$
 C_n=\Phi_n(\alpha,\beta)=\Phi_m(A,B).
$$
If a witness is absent then $C_n=y^2$ for an odd integer $y>0$. Here we use the [real-root return theorem](return-rank.md) with $n\ge15$ and two distinct odd primes. The factor is odd since at two the roots either reduce to a zero and a unit, or coincide as units and $\Phi_m(1)=1$.

## 2. The sign at each coefficient prime

Let $\zeta$ be a primitive $m$th root. Take one $i$ from each pair $\pm i$ of units modulo $m$ and put $\xi_i=\zeta^i+\zeta^{-i}$. Split the product using
$$
 \Phi_m(\sqrt A,\sqrt B)=\prod_i(Z-\xi_i\sqrt M)=u+Z\sqrt M\,v
$$
with compatible square roots. The product has $2r$ factors. The elementary symmetric functions of the $\xi_i$ are rational integers by Galois invariance, so $u,v$ are integers. On changing the sign of $\sqrt B$ the conjugate factor appears, giving
$$
 y^2=u^2-MD v^2,\qquad u\equiv D^r\bmod M. \tag{2}
$$

No odd prime divides both $u$ and $y$. Such a prime would divide both factors above by (2), and cannot divide $Q$. In the residue field the ratio $\sqrt B/\sqrt A$ and its negative would then both have odd order by reduction of $\Phi_m$, impossible. Also $u$ is odd since $MD$ is even and $y$ odd. Finally $y>1$ since
$$
 C_n=\prod_i(D-(2+\xi_i)M)>D^{2r}\ge1,
$$
so $v\ne0$. Consequently $y>|u|$ and
$$
 (u+y)/2>0,\qquad (u-y)/2<0
$$
are coprime integers with product $MD(v/2)^2$.

Let $q\mid Q$ be odd. If $q\mid u+y$, then $(u-y)/2\equiv D^r\bmod q$ is a nonzero square. But the negative integer $(u-y)/2$ has square class supported away from $q$ on primes occurring to odd order in $MD$. All such primes are squares modulo $q$. Indeed $M$ is minus a square unless $|Q|$ is a power of two, in which case there is no such odd $q$. The only possible contribution of $D$ is from $\Delta$ in the even-index case, covered by hypothesis. Since $q\equiv3\bmod4$, this is impossible.

If $2\mid Q$, then $v_2(M)\ge6$ and $D$ is odd. One of $u+y,u-y$ has valuation one, the other at least five by (2). If the higher valuation is on $u+y$ then $(u-y)/2\equiv u\equiv D^r\equiv1\bmod8$. Yet its sign is negative and the only possible odd primes in its square class occur to odd order in $\Delta$ in the even-index case. These are $1\bmod8$, giving a contradiction.

Thus $y\equiv D^r$ modulo each odd prime of $Q$, and modulo four when $Q$ is even. These are the signs needed for the Taylor estimate.

## 3. A single integer error

Define
$$
 F(X)=\prod_i (1-(2+\xi_i)X),\quad
 f(X)=\sqrt{F(X)}=\sum_{i\ge0}c_i X^i,\quad f(0)=1.
$$
We have $F\in\mathbb Z[X]$ with odd linear coefficient $-4r-\mu(m)$ by the sum of the primitive roots. Thus $4^i c_i$ is integral and, writing $s_2(i)$ for the binary digit sum,
$$
 v_2(c_i)=s_2(i)-2i.
$$
Indeed in the binomial expansion in $F-1$, the term of index $i$ has exactly this valuation by the factorial formula. It strictly dominates every previous term since the valuations decrease strictly.

Set $X=M/D<0$ so $y=D^r f(X)$ on the positive real branch. Consider the integer
$$
 E=4^r\left(y-D^r\sum_{i=0}^r c_i X^i\right).
$$
At each prime of $Q$ the series converges and equals $y/D^r$ by §2. The series reduces to one modulo the prime at odd places and modulo four at two. The first omitted term at two can lose at most one bit after multiplying by $4^r$, and the extra powers of $M$ absorb the denominator loss of subsequent terms. We obtain
$$
 |M|^{r+1}\mid 2E.
$$
Also $E\ne0$. When $Q$ is odd, $D$ is even and $c_r M^r$ has strictly lower two-adic valuation than any other term inside the parentheses. For even $Q$ we use
$$
 v_2(M)\ge6,\qquad v_2(M)>1+s_2(r+1), \tag{3}
$$
automatic under (1) since $s\ge2r$. The first omitted term dominates every later term at two. Indeed for a jump of $j\ge1$ the valuation increases by at least $j(v_2(M)-2)+1-s_2(r+1)>0$.

## 4. Bound the real error along a cut

Let $L_m=\max_{|z|=1}|\Phi_m(z)|$. For real $X<0$,
$$
 \left| f(X)-\sum_{i=0}^r c_i X^i\right|
 \le \frac4\pi\sqrt{L_m}\,|X|^{r+1}. \tag{4}
$$
To see this, use the branch of $f$ on the plane slit along $[1/4,\infty)$ obtained by multiplying the square roots of its linear factors, each positive at zero. Integrate
$$
 \frac{f(w)}{w^{r+1}(w-X)}
$$
around the poles at zero and $X$. The sum of residues is the Taylor remainder divided by $X^{r+1}$. The large circle contributes zero in the limit since $f(w)=O(|w|^r)$. The two edges of the slit remain, with no contribution from small circles around the finitely many branch points since $f$ stays bounded there. For $w\ge1/4$ choose $|z|=1$ with $z+z^{-1}=1/w-2$. Then
$$
 F(w)=w^{2r}z^{-2r}\Phi_m(z).
$$
Each boundary value has absolute value at most $w^r\sqrt{L_m}$. The two integrals after division by $2\pi$ are bounded in sum by $\sqrt{L_m}\int_{1/4}^\infty w^{-2}\,dw/\pi$, giving (4).

Combining $|M|^{r+1}\le2|E|$ with (4) gives a necessary condition for failure,
$$
 D\le \frac8\pi 4^r \sqrt{L_m}\ \le\ \frac8\pi 16^r, \tag{5}
$$
where the last inequality bounds each cyclotomic factor on the circle by two.

Under (1), $s\ge2r$. We have $\alpha\ge1+\sqrt2$ from the coefficient hypotheses and $\alpha-|\beta|\ge1$ from $P\ge1$ or $\sqrt\Delta\ge1$. If $\alpha\ge3$, then $Z\ge\alpha^{s-1}$, so $D\ge3^{4r-2}>(8/\pi)16^r$ for $r\ge2$. Otherwise $|\beta|/\alpha<2/3$ and $Z\ge(1-(2/3)^4)\alpha^{2r}$. Its square also exceeds the right side of (5) already at $r=2$, with an increasing ratio thereafter. This proves (1).

**Smaller strides.** The proof of (5) needs only $s\ge1$ and, for even $Q$, (3). Thus one can instead check that $D$ exceeds the bound in (5). A convenient upper bound for $L_m$ is the sum of the absolute coefficients of $\Phi_m$. For example $n=15$, $P=12$, $Q=-1$ gives $D=144$, $r=2$ and coefficient sum 7. This passes the first bound even with $s=1$. This alternative does not give a general result at squarefree indices. The [cyclotomic coefficient bound](normal.md#3-application-to-heights) gives $\log L_m=o(\varphi(m))$, so for fixed coefficients and growing $m$ a lower limit of $s\log_2(\alpha)/\varphi(m)$ strictly above $1/4$ suffices.

## Checks and scope

Run [audit_mixed_signs.py](audit_mixed_signs.py) with Python and SymPy. It checks the splitting identity, exact denominator valuations and witness criterion on finite inputs. It does not verify the return theorem or the contour argument. This draft has no Lean verification and makes no priority claim. The coefficient restrictions enter the local signs. Positive $Q$ at odd indices, complex roots and small repeated parts in general remain outside this proof.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, illustrations and verification.
