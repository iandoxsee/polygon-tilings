# Four factors in a rooted forest

**Proposed theorem, independent of the domino classification.** The weight $\lambda>0$ per connected component is rational. Then no nontrivial product equality among the [rooted-forest modes](curves.md#2-a-different-model-from-graph-enumeration) can involve just four factors, even with repetitions. Together with the three-factor argument there, this proves full recurrence order $2^k$ for $k\le4$ at every positive rational weight. For a nonintegral rational weight only even lengths of relations are possible, giving the same conclusion through $k=5$.

In contrast, [four-factor exceptions at algebraic weights are dense](curves.md#3-how-often-can-the-order-drop). Here the obstruction comes from the simultaneous requirements at real and finite places. The proof was developed with extensive assistance from Astra. We make no priority claim.

~~~text
λ = a/b    ->   a hypothetical relation gives a positive number Q

At finite places        Q/b² is an algebraic integer
At every real image     0 < Q/b² < 1

A nonzero integer norm cannot be smaller than 1.
~~~

## 1. Pairing a relation

The proof works with any algebraic integers $\gamma_i$ whose conjugates all lie in $[0,4]$. Choose either root $y_i$ of
$y_i+y_i^{-1}=2+\lambda+\gamma_i$
for $i=1,2,3,4$. Assume $y_1y_2y_3y_4=1$ and no pair multiplies to one. For forests take $\gamma_i=2-2\cos(\pi j_i/k)$, and choose the other root to represent an inverse.

Write $\lambda=a/b$ in lowest positive terms and set

$$
Q=\prod_{j=2}^4\frac{(y_1y_j-1)^2}{y_1y_j}.
$$

This is independent of which factor is designated first. Each of the three partitions into pairs contributes once, and complementary pair products are reciprocal. No factor is zero.

## 2. Integrality after division by the squared denominator

Take a number field containing the data and any finite valuation $v$. If $v(b)=0$ all the roots are units, so $v(Q)\ge0$. Otherwise put $r=v(b)>0$. The traces $V_i=y_i+y_i^{-1}$ have valuation $-r$, so each root has valuation $r$ or $-r$. There must be two of each since their product is one.

For exactly one of the three pairs containing index one, $v(y_1y_j)=\pm2r$ and its contribution to $v(Q)$ is $-2r$. For the two other pairs we have $v(y_1y_j)=0$ and

$$
V_1-V_j=(y_1-y_j)(1-1/(y_1y_j)).
$$

The left side is integral since it equals $\gamma_1-\gamma_j$, and $v(y_1-y_j)=-r$. Thus $v(y_1y_j-1)\ge r$. The two contributions are at least $2r$ each. Hence $v(Q)\ge 2r$ and $Q/b^2$ is integral.

## 3. The archimedean bound

At every embedding the roots are positive real because the trace exceeds two. Write $t_i=\log y_i$ at that embedding. They sum to zero and

$$
L=\operatorname{arcosh}(1+\lambda/2)\le |t_i|\le
U=\operatorname{arcosh}(3+\lambda/2).
$$

The gap $U-L$ decreases as $\lambda$ increases, by differentiating. At $\lambda=1$ we have $U=2L$ and $L<1$. At $\lambda=0$ the limiting gap is $\operatorname{arcosh}3<2$.

**Two positive and two negative logs.** Their magnitudes satisfy $M+h=B+E$ with $M$ largest and $h$ smallest. The three absolute pair sums are $M+h,M-B,M-E$. Concavity of $\log\sinh$ on positive arguments gives

$$
\begin{aligned}
\sqrt Q
&\le 8\sinh((M+h)/2)\sinh^2((M-h)/4)\\
&=(2\cosh M-2\cosh h)\tanh((M-h)/4)\\
&\le4\tanh((U-L)/4)<U-L .
\end{aligned}
$$

This is below 1 for $b=1$ and below 2 otherwise.

**One log against three.** Here $3L\le U$, which forces $\lambda<1/2$. At $1/2$ one has $2\cosh(3L)=(5/2)^3-3(5/2)>13/2=2\cosh U$, and $3L-U$ increases. In particular $b\ge3$.

Take the largest absolute log $M$ first. The three absolute pair sums add to $2M$, so the same concavity gives
$\sqrt Q\le8\sinh^3(U/3)<8(2/3)^3<3$.
Indeed $\cosh U<13/4<25\sqrt{13}/27=\cosh(3\operatorname{arsinh}(2/3))$.

In every case $0<Q/b^2<1$ at every embedding, contradicting its nonzero integral norm. This proves the theorem. The argument leaves longer relations open.
