# An elementary bound in two coefficient ranges

This argument attacks the untwisted square in [the exact criterion](squarefree-frontier.md). It applies at every squarefree $n>30$, with an additional restriction for the second range. It is a paper argument. The constants emphasize uniformity.

Write $d=\varphi(n)/2$, $k=\lfloor d/2\rfloor$, $H(B)=2^{5d+4}B^d$. Suppose the correction $t$ in the criterion equals one. Then there is a witness in either of these ranges.

1. $|P|^{2k+2-d}>2H(4)|Q|^{k+1}$.
2. $d$ is even, $n$ is not twice a prime and $|Q|>2H(n^2)|P|^{2k+2}$.

The second includes negative discriminants with large positive $Q$. For example, let $n$ have at least two odd prime factors and $r(r+1)<n$ for every prime divisor $r$. Then $d$ is even and no correction is possible, by the rank divisibility in the exact criterion. Both ranges apply with no congruence restrictions on admissible $P,Q$.

## Reduction

For a primitive $n$th root $\zeta$ put $c_j=2+\zeta^j+\zeta^{-j}$, once per unit class up to sign. Pairing conjugate factors of the homogeneous cyclotomic polynomial at the characteristic roots gives
$$
 A_n=\prod_j(P^2-c_j Q).
$$
It is an integer, as are all lower homogeneous cyclotomic factors by symmetry. Since $U_m=\prod_{a\mid m,\ a>1} A_a$, the product of the absolute divisor terms at $n$ equals $|A_n|$ times a square. Indeed each proper factor occurs $2^{\omega(n/a)}$ times. Thus failure with $t=1$ forces $|A_n|$ to be a square.

## An integer gap

Suppose $F(X)=\prod_{j=1}^d(1-a_j X)$ is integral with distinct positive $a_j\le B$, $B\ge1$. Let $x\ne0$ be rational and $W>0$ an integer with $W x^i$ integral through $i=k$. We claim $W^2 F(x)$ cannot be an integer square if
$$
 2H(B)\max\big(|x|, W |x|^{k+1}\big)<1.
$$

Truncate the square root with constant term one at degree $k$ to get $T$. Then $D T$ has integer coefficients for $D=4^k$. In the binomial expansion in $F-1$, the coefficient of power $j\ge1$ is $(-1)^{j-1}2\operatorname{Catalan}_{j-1}/4^j$. Put
$$
 R=D^2F-(DT)^2.
$$
It is an integer polynomial, vanishes through degree $k$, and is nonzero because $F$ has simple roots.

For the sum of absolute coefficients, $\|F\|_1\le (2B)^d$. On the circle of radius $1/(2B)$ the analytic square root has modulus at most $(3/2)^{d/2}\le 2^d$. Cauchy's estimate and summing a geometric progression give $\|T\|_1\le 2^{d+1}(2B)^k$. Consequently
$$
 \|R\|_1\le 16^k\big((2B)^d+2^{2d+2}(2B)^{2k}\big)<H(B).
$$
For $|x|<1/(2H(B))$ the first nonzero coefficient of $R$ dominates all later terms after factoring out the initial power of $x$, since its absolute value is at least one. Similarly $F(x)>1/2$. Hence
$$
 0<W^2|R(x)|\le H(B)W^2|x|^{k+1}<W/2.
$$
If $W^2 F(x)$ were an integer square, $X=DW\sqrt{F(x)}$ and $Y=DW T(x)$ would be integers. But $|X^2-Y^2|$ is then at least $X>W/2$, a contradiction.

## Substitutions and limits

The $c_j$ are distinct and lie in $(0,4)$, and their symmetric functions are integral by Galois invariance. In range 1 take $a_j=c_j$, $B=4$, $W=|P|^d$, $x=Q/P^2$. Then $W^2 F(x)=A_n$. The displayed range implies both smallness conditions because $2k+2-d$ is one or two and $|Q|\ge1$.

In range 2, $\prod_j c_j=\Phi_n(-1)=1$. For odd $n$ use $\Phi_{2n}(1)$, and for $n=2m$ with $m$ odd composite use $\Phi_m(1)$. Also $c_j\ge 4\sin^2(\pi/(2n))\ge 4/n^2$. Thus $a_j=1/c_j$ give an integral $F$ with $B=n^2$. Take $W=|Q|^k$ and $x=P^2/Q$, so $W^2 F(x)=A_n$ by evenness of $d$. The two smallness conditions follow immediately.

This is a Runge-type argument. The ranges leave the region $P^2$ comparable to $|Q|$ open. They shrink relative to that region as $d$ grows. A prime correction generally makes the leading square root irrational, so this integer gap alone cannot handle it. This bound does not improve the uniform index cutoff.

## Independent arithmetic check

[This script](audit-height-gap.py) builds $A_n$ by Möbius inversion from the recurrence and uses integer square roots at the edges of the claimed ranges. For squarefree $31\le n\le150$ it verified 292 first-range and 270 second-range nonsquares, including both signs of $Q$. This checks the square obstruction itself, irrespective of any correction.
