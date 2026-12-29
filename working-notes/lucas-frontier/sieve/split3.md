# Eliminating the orientation at every cutoff when one factor is 3

At $m=3s$, $s\ge5$ prime, the [simultaneous system](pair_transport.md#1-the-equations) uses $2(s-1)$ unknown bits. The following equivalent linear test has exactly $s-1$ unknown bits. It applies to the ordinary targets and both exceptional signs, even when the convolution operators below are singular. It does not yet prove inconsistency for every $s$ and cutoff.

## Why two convolutions appear

At level 3 the target at 2 is one for every label. The cutoff $a\equiv1\bmod3$ makes that row zero. By [reflection](pair_fold.md) we can therefore use $a=3b$, $0\le b<s$. Label each unit position by $j=sx+3y\bmod3s$, with $x=1,2$ and $y\ne0\bmod s$. Retain the marginal $V_y=X_{1,y}+X_{2,y}$ and write $W_y=X_{2,y}$. Our goal is to remove $W$.

Use $f(t)=(t\bmod s)\bmod2$ and $F_i(t)=((si+3t)\bmod3s)\bmod2$. A change of orientation in a varying term has the same cost in either direction,

$$
 K(t)=F_1(t)+F_2(t)=1+[s<3(t\bmod s)<2s].
$$

Indeed exactly one of $s+3(t\bmod s)$ and $2s+3(t\bmod s)$ wraps in the middle third, and elsewhere both or neither wrap. For a kernel $H$ write $(H*W)(k)=\sum_y H(ky)W_y$ and put $K_b(t)=K(t+b)$.

Write $T_i(k)$ for the target at the upper multiplier $(i\bmod3,k\bmod s)$, including $T_1(1)=0$. Let $D_i(k)$ be the upper error when we assign all the marginal to orientation 1,

$$
 D_i(k)=T_i(k)+\sum_y V_y\big(F_{i-1}((k-1)y+b)+F_i(ky)+F_1(y)+f(b)\big).
$$

For $i=1$ a change of orientation has no effect on the first varying term. For $i=2$ it contributes $K_b((k-1)y)$. Thus the upper equations are precisely

$$
 (K*W)(k)=D_1(k)+c,\qquad (K_b*W)(k-1)=D_1(k)+D_2(k),\qquad k\ne0,
$$

where $c=(K*W)(1)$ is enforced automatically by the first equation at $k=1$. The lower level $s$ uses only $V$ with position $3y\bmod s$. The lower level 3 requires the sum over $j\equiv2\bmod3$ to be one. Hence

$$
 \sum W_y=L=1+[s\equiv2\bmod3]\sum V_y.
$$

The second convolution at argument zero requires $D_1(1)+D_2(1)=K(b)L$. Its only missing nonzero argument is $-1$. Fill it from the total sum of the convolution over nonzero arguments, which must be $L\sum_{t\ne0}K_b(t)$. This gives two output vectors $P_0,Q$ on the multiplicative group, taking $P_0(k)=D_1(k)$ and $Q$ equal to the filled second output. They depend only on $V$ and the given targets.

## Exact elimination without dividing by a singular operator

Choose a generator $g$ modulo $s$. Encode functions by $\sum_{i=0}^{s-2} H(g^i)t^i$ and encode $W$ with the exponents negated modulo $s-1$. Write $A_0,B$ for the polynomials of $K,K_b$ and $T=t^{s-1}+1$. Multiply the first equation by $1+t$ to remove $c$. Indeed, in the quotient by $T$ the kernel of multiplication by $1+t$ consists precisely of vectors equal to their cyclic shift, hence constant. The value at the identity then gives $c=(K*W)(1)$ because $D_1(1)=0$.

Put $A=(1+t)A_0$, $P=(1+t)P_0$. The equations are now

$$
 AW=P,\quad BW=Q\pmod T,\qquad W(1)=L.
$$

Compute $D=\gcd(A,B,T)$, $M=T/D$ and polynomials $e,w$ with $eA+wB\equiv D\bmod T$. Any solution must satisfy $DW\equiv eP+wQ\bmod T$. Thus $D$ must divide $eP+wQ$ and $W$ is prescribed modulo $M$ by

$$
 W_*=\frac{eP+wQ}{D}\bmod M .
$$

Test both original polynomial equations at $W_*$. These tests are necessary and sufficient for the convolution pair because multiples of $M$ annihilate both $A$ and $B$ modulo $T$. If $M(1)=0$ also require $W_*(1)=L$. Otherwise add $M$ if needed to enforce the augmentation. For any feasible $V$ there are exactly $2^{\deg D-M(1)}$ lifts, viewing $M(1)$ as 0 or 1. In the implementation one may take the polynomial quotient even if division leaves a remainder, since checking both congruences afterwards will detect failure.

All these tests are linear in $V$ with the given right sides. There is no remaining scalar to choose.

## A case with at most two lifts

Suppose $s>7$, $N=(s-1)/2$ is an odd prime and 2 has order $N-1$ modulo $N$. Take $b\ne0$. Every feasible marginal has exactly one lift in the middle third $s<3b<2s$ and two elsewhere.

To see this, $T=(t+1)^2(1+t+\cdots+t^{N-1})^2$. The long factor is irreducible because Frobenius acts as squaring on primitive $N$th roots, with orbit length $N-1$. Modulo $t^N+1$ the coefficients of $B$ are $K(b+u)+K(b-u)$ on sign pairs. They cannot all be one, since the symmetric difference of two translates of the middle third has size strictly below $s-1$ for $s\ge7$. They cannot all be zero, since a nonempty proper interval modulo a prime is not fixed by translation by $2b\ne0$. Thus the long factor cannot divide $B$.

Evenness of $K$ gives $A_0=(1+t^N)A_1$, so $(1+t)^2$ divides $A$. Now $B(1)=1+K(b)$ is one in the middle third and zero elsewhere. Thus $D=1$ in the middle third. Outside it, $D$ is $1+t$ or $(1+t)^2$. Either way $\deg D-M(1)=1$, as claimed.

## Verification

The [independent comparison](split3.py) forms the original four-floor operator by direct integer division. It checks all nullities and 83,128 target memberships against polynomial elimination for primes from 5 through 79. Only the two known labels at 15 survive. Run with Python 3.10+.

~~~sh
python3 -B split3.py
~~~

[Scope and verification](dual.md). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and exposition. Draft for independent review.
