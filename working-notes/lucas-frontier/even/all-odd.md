# Removing the support restriction at odd indices

**Proposed proof, for independent review.** This supersedes the sufficient conditions in the [quarter-interval note](split.md) if correct. It uses §§4, 6 and 7 of the [odd-coefficient manuscript](../../fibonacci/unrestricted.md), called the *base paper* below. The new deduction is not a Lean theorem. In particular we must justify using the path argument at a prime level.

**Claim.** Let $4\mid P$, $H$ odd, $\gcd(P,H)=1$, $|P|>2|H|$. In the sequence $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-H^2U_i$, every **odd** $m\ge5$ has a prime not dividing $P^2-4H^2$ that first appears at $m$ and has odd valuation in $U_m$.

The key observation is that the upper quarter of the positive representatives computes a **single** centered sum modulo two. The older sixth-interval argument gave a difference of two sums, which required an auxiliary factor of three. We can use the four-term relation directly here.

## 1. A putative exception gives a floor law

By changing signs take $P>0$ and $H\equiv1\bmod4$. Select the **plus** factor $B_m^+=N(P+H\xi)$, with $\xi=\zeta_m+\zeta_m^{-1}$. Section 1 of the [quarter-interval note](split.md) applies equally with the opposite sign of $H$. If the claim fails, $B_m^+$ is a square or $q$ times a square with $q$ the largest prime dividing $m$. In the latter case $d=m/q^{v_q(m)}$ divides $q-1$ or $q+1$.

Define, for odd $x$ with $m\nmid x$,
$$
 F_m(x)=\sum_{m/4<j<m/2,\ (j,m)=1}\lfloor xj/m\rfloor\bmod2.
$$
Use odd lifts, unique modulo $2m$. We get, for odd units $u$ modulo $m$,
$$
 F_m(xu)+F_m(x)=\epsilon[d\mid x]\chi_q(u), \tag{A}
$$
where $\epsilon$ is 0 or 1 according to the two alternatives and $\chi_q$ is 0 on squares and 1 on nonsquares.

Indeed compare $P+H\xi$ with $\xi$ by [QuarterLaw.upper_law](../../lean/FirstPrimes/QuarterLaw.lean), derived from [MovingLaw.unit_case and trace_norm](../../lean/FirstPrimes/MovingLaw.lean), with the single unit
$$
 E=\zeta_m^{x(1-u)/2}(1-\zeta_m^{xu})/(1-\zeta_m^x).
$$
One may take positive $u$ by periodicity. The first form is positive everywhere and the second is negative just on the upper quarter. At place $j$, $E$ is $\sin(\pi jxu/m)/\sin(\pi jx/m)$, giving the left side. The Jacobi symbol for a square denominator is 1. In the extra-prime case only the residue at $q$ remains. The reduced root has order $d$ and $E$ reduces to $u$ when $d\mid x$.

If $d\nmid x$, replacing $x$ by $q^{v_q(m)}x$ applies Frobenius repeatedly and does not change the local symbol. At this new argument the left side is zero. To see it, put $s=m/d$. The summand is now a function of $j\bmod d$ invariant under negation. Before removing multiples of $q$, the sum over $j\in(ds/4,ds/2)$ with $(j,d)=1$ equals the upper-quarter sum at $d$. For $s=4h+1$ remove full periods, each cancelling by reflection. For $s=4h-1$ the interval after translating the right end to $-d/2$ starts at $-hd-d/4$, so reflection and full-period cancellation give the same result. Removing multiples of $q$ subtracts that sum with $x$ replaced by $qx$ and $s$ by $s/q$. These agree since $q\equiv\pm1\bmod d$. Under failure, all other valuations are even. Thus the entire Jacobi symbol equals the single residue symbol before and after this shift, so the vanishing at the shifted argument suffices. This proves (A).

The same interval cancellation with $k=\operatorname{rad}(m)$ and $x=(m/k)y$ gives (A) at $k$, now with $d=k/q$. Indeed the unit condition on $j$ is unchanged, the indicator descends prime by prime and the multiplier $u$ can be lifted identically. If $k=3$, reduce to 9 instead. The upper-quarter sum at 9 contains only $j=4$. At $x=1$, $u=-1$ forces $\epsilon=1$, while $u=5$ gives zero on the left and one on the right. Henceforth $k\ge5$ is odd and squarefree.

## 2. Convert (A) to a relation on pairs

We record the definitions to specify all factors of two. Take $A(r)=\{r\}-1/2$ for nonintegers, zero at integers. Write $z_v(a)$ for the centered residue between $-v/2$ and $v/2$. For $(c,e,k)=1$ put
$$
 D_v(c,e)=v\sum_{i\bmod v}A(ci/v)A(ei/v),\quad
 U_v^*(c,e)=\big(D_v(c,e)-D_v(c,2e)\big)/2,
$$
$$
 I(c,e)=\sum_{v\mid k}\mu(k/v)U_v^*(c,e),\qquad
 B(c,e)=\sum_{v\mid k}\mu(k/v)(k/v)U_v^*(c,e).
$$
Write congruences of rational numbers modulo $2\mathbb Z_{(2)}$, so that even differences are meaningful even when separate quantities are half-integral.

By pairing opposite representatives and inclusion-exclusion as in §4 of the base paper,
$$
 B(c,e)=-\sum_{0<j<k/2,\ (j,k)=1} A(cj/k) z_k(ej).
$$
Since $2j-z_k(2j)=k[j>k/4]$ on this interval,
$$
 B(c,2)-2B(c,1)= k\sum_{k/4<j<k/2,\ (j,k)=1} A(cj/k).
$$
Subtract this identity at $c=x$ from that at $c=xu$. On the right the linear terms differ by an even integer and the constant terms cancel. On the left $B(xu,1)-B(x,1)$ belongs to $\mathbb Z_{(2)}$ and the correction $B-I$ has unchanged residue at $(xu,2)$ and $(x,2)$. For composite $k$ these assertions follow from §4, equation (2) and its preceding paragraph, since the correction depends only on the gcd class. At a prime $k$ we have $B=I$ because $D_1=0$, and $2I(c,e)$ has the same parity for all unit pairs by the elementary centered residue count in that section. Consequently
$$
 I(xu,2)-I(x,2)\equiv \epsilon[d\mid x]\chi_q(u).\tag{B}
$$
Scaling both entries by a unit leaves $I$ unchanged. In particular (B) also holds with second entry 1 by replacing $x$ by an odd lift of $2x$.

## 3. Composite squarefree level

Here $I$ is integral at two. Write $j(c,e)$ for its bit. We use three facts from §4 of the base paper. It vanishes on the axes and at $(1,1)$, obeys $j(e,c)=j(2c,e)$, and satisfies
$$
 j(c,e)+j(e,c)+j(c-e,e)+j(c-e,c)=0. \tag{C}
$$
The move in equation (4) there, followed by unit scaling, expresses $j(c,e)$ as $j(w,1)$ with $\gcd(w,k)=\gcd(ce,k)$. For each prime dividing $e$ and $k$, the move makes the first entry zero modulo that prime and removes the prime from the second entry. Squarefreeness permits a representative of the second entry having valuation one at each such prime.

First exclude $\epsilon=1$. Take $y\equiv0\bmod d$, varying its residue modulo $q$ outside $0,-1$. In (C) at $(y+1,y)$ the first two terms sum to $\chi_q(2)$ by the swap, scaling by the inverse of $y+1$, and (B). The fourth term $j(1,y+1)$ is zero since $y+1$ is a unit and $d>1$. Thus $j(1,y)=j(2y,1)$ is constant. But (B) makes it vary between squares and nonsquares of $y\bmod q$. Both occur outside $0,-1$ because $q\ge5$. This is impossible.

Now (B) makes $j(w,1)$ constant on each nonzero gcd class, since units act transitively there. The zero class gives zero by the axis rule. The move therefore makes $j(c,e)$ symmetric for primitive pairs. Applying (C) at $(x+y,y)$ gives $j(x,y)=j(x,x+y)$. Symmetry and this shear, or the Euclidean algorithm, reduce every primitive pair to an axis. Thus $j$ vanishes identically.

## 4. Prime level and the possible half-integer

Here $k=q\ge5$, $d=1$. Set $J=I(1,1)=(q^2-1)/48$, using the evaluation in §4 of the base paper. On unit pairs, scaling and (B) imply
$$
 I(c,e)\equiv J+\epsilon\chi_q(c/e).
$$
Use the **signed** four-term identity before reducing modulo two, for $c,e,c-e$ units:
$$
 I(c,e)+I(e,c)+I(c-e,e)-I(c-e,c)=0.
$$
For clarity, this is an exact identity. In the cotangent calculation of §4 put $a=\cot(\pi ci/q)$, $b=\cot(\pi ei/q)$, $w=(ab+1)/(b-a)$ and $s,t$ the doubled-angle cotangents. The four terms after multiplication by eight and summation over $1\le i<q$ have combined summand $a(b-t)+b(a-s)+w(b-t)-w(a-s)=2(ab-st)$, which sums to zero by doubling. This calculation does not require integrality of $I$.

Taking $e=1$ and $c$ outside $0,1$ now gives
$$
 2J+\epsilon\chi_q(c)\equiv0.
$$
Both character values occur. Hence $\epsilon=0$ and $2J$ is even, forcing $q\equiv\pm1\bmod8$. If $q\equiv7,9\bmod16$ use (A) at $x=1,u=q+2$. The floor sum is the sum of the integers strictly between $q/4$ and $q/2$. For $q=16a+7$ the range is $4a+2$ through $8a+3$, and for $q=16a+9$ it is $4a+3$ through $8a+4$. Both sums are odd. We are left with $q\equiv\pm1\bmod16$, so $J$ is even and $I$ vanishes modulo two on all unit pairs. The axes vanish by definition. Again $I$ is even on every primitive pair.

## 5. Why the zero bit is impossible

We spell out which requirements of the base paper survive. In both remaining cases $k>1$ is odd, $I(c,e)\in2\mathbb Z_{(2)}$ for all primitive pairs and
$$
 16\mid J_2(k)=\prod_{p\mid k}(p^2-1).
$$
For the remaining prime case we even have $32\mid J_2(k)$. No auxiliary factor of three is needed.

Use §6 of the base paper at the **single level** $L=k$, with no lower-level term. Choose the path anew when comparing with an endpoint of denominator $2C$. The halved path is only used for the current pair of endpoints. Every adjacent pair of denominators is coprime. Each edge of the path and its halved version contributes a difference equal to twice $I$ in one orientation. Hence (8) holds edge by edge. The unweighted identity (10) holds at every divisor $v$ of the level. Upon summation its length term cancels between paths, and its interior corrections are multiples of $J_2(k)$ by the gcd-square identity there. Divisibility by 16 suffices. Thus (11) holds with just $P_k(n,C)$ for every odd positive $n$ coprime to $C$ with $k\mid C$.

Equation (12) of §7.1 also holds at a single prime level. The reciprocal terms cancel by the definition of $J_2$, and $\sum_{v\mid k}\mu(k/v)=0$ only requires $k>1$. Comparing $C$ and $2C$, the factor $J_2$ disappears after division by eight and reduction modulo two. This gives equation (13) with operator $\prod_{r\mid k,\ r\ {\rm prime}}(1+T_r)$, where $T_r$ multiplies the argument by $r$. Now apply §§7.2–7.3 unchanged. An auxiliary odd prime $p\nmid k$ with $2^b\equiv-1\bmod p$ exists as in §7. The operator has nonempty support containing 1, consisting of odd divisors of $k$ prime to $p$. Those are the only support requirements for the final parity obstruction, also isolated in [ParityObstruction.obstruction](../../lean/FirstPrimes/ParityObstruction.lean). This contradiction proves the claim, subject to review of the deductions above.

**Checks.** [Exact rational tests](pairs.py) check the signed identity and the reduction from the upper-quarter floor sum to differences of $I$, including the half-integral cases. The older [integer certificate](verify.cpp) is independent of this argument and is no longer needed for the proposed conclusion. Arbitrary even indices remain outside this proof.

See the [review and numerical checks](../review/squares.md) and the [extension to even indices](../even-indices.md).
