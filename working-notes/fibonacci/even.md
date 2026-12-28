# Two tests beyond odd coefficients

Take $U_0=0,U_1=1$ and $U_{n+2}=P U_{n+1}+C U_n$. The companion $V$ starts at $2,P$. A witness at $N$ is a prime dividing $U_N$ to an odd power, absent from earlier positive terms and from $P^2+4C$. In this note $p$ denotes an odd prime and $b\ge1$.

The cases $(1,4)$ and $(6,1)$ are outside the two-odd-coefficients argument and the Pell conic. Granville's [Theorem 3](https://arxiv.org/abs/1212.6306) assumes $C\equiv2\pmod4$. The arguments below give partial results. They are independent of the modular sign arguments in the other drafts. They make no priority claim.

| Parameters | Indices with a proposed proof of a witness |
|---|---|
| $(1,4)$ | $2p$ for every odd prime, and $p^b$ for $p\not\equiv\pm1\pmod{16}$ or $p=17$ |
| $(6,1)$ | All $p^b$, and $2p$ unless $p\equiv1\pmod{48}$ |
| $(6,1)$ | All $2^a p^b$ with $1\le a\le3$ and $b\ge2$ |

The direct [check](evencheck.py) ([output](evencheck.txt)) through 4,096 gives failures exactly at 4, 8 and 18 for $(1,4)$ and none for $(6,1)$ above index two. These are bounded results. At 4, 8 and 18 the cyclotomic factors are $9,49,361$ respectively.

**Can ordinary sampling already explain them?** Sampling a plus-sign recurrence with coefficients $P_0,C_0$ at step $w$ changes them to $V_w(P_0,C_0),-(-C_0)^w$. Positive second coefficient requires odd $w$ and positive $C_0$. For $(1,4)$ the equation $C_0^w=4$ gives $w=1$. For $(6,1)$ we need $C_0=1$. With $P_0=1$ the traces at 3 and 5 are 4 and 11, and with $P_0\ge2$ the trace at 3 is already at least 14. Monotonicity excludes $w>1$. This covers exact sampling of integer recurrences with positive first coefficient.

## Shared arithmetic

Let $A_N=\Phi_N(\alpha,\beta)$ for the roots of $X^2-PX-C$. As usual $U_N=\prod_{d\mid N,d>1} A_d$. For $N=2^a p^b$, an odd prime $\ell\mid A_N$ away from $2p$ gives order $N$ for $\alpha/\beta$ in the residue field, hence it is new and outside the discriminant. Its valuation is unchanged in $U_N$. The prime $p$ itself can divide $A_N$ only at order $2^a$, allowing order one for coincident roots. Indeed reduction of $\Phi_N$ modulo $p$ gives $\Phi_{2^a}^{\varphi(p^b)}$. The roots are units modulo any such odd prime in these two sequences. Thus if $A_N$ is odd, failure requires a square or $p$ times a square.

At $N=p^b$ the factor is $U_{p^b}/U_{p^{b-1}}$. For $a\ge1$, put $r=2^{a-1}p^{b-1}$. The factor is $V_{rp}/V_r$, by cancellation of $U_{2j}/U_j=V_j$.

## The pair $(1,4)$

At $2p$ we have $A_{2p}=V_p\equiv1+4p\equiv5\pmod8$, by the recurrence from $V_1=1,V_2=9$. This is nonsquare. Order two at $p$ would require $p\mid U_2=1$.

At an odd prime power the only possible discriminant prime is $p=17$. All terms of positive index are odd. Modulo 3 the recurrence returns to $(0,1)$ after eight steps and its odd-index values in order are $1,2,2,1$. Thus $p\equiv\pm3\pmod8$ gives ratio 2 for every $b$ since $p^2\equiv1\pmod8$. For $p=17$ the ratio is 1 modulo 3, excluding 17 times a square. To exclude a square for $p=17$, the ratio must also be divisible by 17 to odd exponent. Here is the valuation check. With $w=17^{b-1}$ write
$$
 \frac{U_{17w}}{U_w}=2^{-16}
 \sum_{j=0}^{8}\binom{17}{2j+1} V_w^{16-2j}(17 U_w^2)^j.
$$
The first term has valuation one since $V_w^2-17U_w^2=4(-4)^w$. All others are divisible by $17^2$.

Modulo 7 the state after 16 steps is $(0,2)$, a square multiple of the initial state. At odd indices through 15 the values are $1,5,1,6,3,1,3,4$. Hence for $p\equiv\pm7\pmod{16}$ the ratio is nonsquare for every $b$, since the powers alternate between $1$ and $p$ modulo 16. Together these residue classes give the table.

## The pair $(6,1)$ at odd prime powers

More generally let $P\ge4$ be even and $C=1$. For any positive odd $w$ and odd $j>1$ the quotient $U_{wj}/U_w$ is nonsquare. Indeed let $t=V_w/2$ and $D=t^2+1$. Sampling the roots gives
$$
 (V_{wj}/2)^2+1=D(U_{wj}/U_w)^2.
$$
If the quotient were $y^2$, the equation $X^2+1=DY^4$ would have two positive solutions $(t,1)$ and $(V_{wj}/2,y)$. This contradicts [Chen and Voutier, Theorem D](https://arxiv.org/abs/1401.5450) since $D\ge3$.

For $(6,1)$ the only odd discriminant prime is 5. At $N=5^b$ put $w=5^{b-1}$. The factor is $V_w^4+3V_w^2+1$, which is 1 modulo 3 since every odd-index trace is divisible by 3. This excludes five times a square. The odd prime-power statement follows.

## The pair $(6,1)$ at twice a prime

At $2p$, $A_{2p}=V_p/6$ is odd since $V_j\equiv2\pmod4$ for all $j$. The exceptional prime $p$ could divide the factor only if $p\mid6$. At $p=3$ the factor is $39$, with witness 13. For $p>3$ we need only exclude squares.

The trace quotient modulo 3 is $p$ by the linear term of the odd trace polynomial. Modulo 8 the quotient is $1,7,1,7$ for $p=1,3,5,7\pmod8$, by applying $V_{j+4}=38V_{j+2}-V_j$ to odd indices and dividing by six. Thus a square requires $p\equiv1\pmod{12}$. Modulo 19 the odd traces have period eight with list $6,6,13,13$. Hence $p\equiv5\pmod8$ gives quotient $-1$, a nonsquare. Modulo seven the odd traces have period sixteen with list $6,3,3,6,1,4,4,1$. Hence $p\equiv9\pmod{16}$ again gives $-1$, a nonsquare. This leaves only $p\equiv1\pmod{48}$.

## A large-coefficient test at repeated odd powers

Continue with $(6,1)$. Suppose $a\ge1$ and $b\ge2$. Write $T=V_r$ and $Q=(-1)^r$, with $r$ as above. Then $T\ge6^r\ge6^p$ and $v_2(T)=1$. We claim $A_{2^a p^b}$ cannot be a square, **for every** $a$.

Let $L_0=2$, $L_1=X$, $L_{j+2}=XL_{j+1}-QL_j$. Sampling gives
$$
 A_{2^a p^b}=L_p(T)/T=T^{p-1} f(T^{-2}),\qquad
 f(z)=\prod_{j=1}^{(p-1)/2}\left(1-4Q\cos^2\!\frac{(2j-1)\pi}{2p}\ z\right).
$$
The product follows by evaluating $L_p(2\sqrt Q\cos\theta)=2Q^{p/2}\cos(p\theta)$ with a consistent square root. The polynomial $f$ is integral by the recurrence, with $f(0)=1$, $f'(0)=-pQ$.

Let $M=(p-1)/2$, $k=\lfloor M/2\rfloor$ and $\sqrt{f(z)}=\sum c_j z^j$ at zero with positive constant term. For $j>0$, $c_j$ has denominator exactly $2^{j+v_2(j!)}$. Indeed the binomial expansion has dyadic coefficients, and the $j$th binomial term uses the odd linear coefficient to the $j$th power. Its valuation $-j-v_2(j!)$ is strictly smaller than that of every preceding term.

On $|z|=1/4$ the square root has modulus at most $2^{M/2}$. All roots of $f$ lie strictly outside that circle. Cauchy's estimate therefore gives
$$
 \left|\sqrt{A_{2^a p^b}}-\sum_{j=0}^k c_jT^{M-2j}\right|
 \le\frac{2^{M/2}4^{k+1}T^{M-2k-2}}{1-4/T^2}<4^{-k}.
$$
For the strict inequality, multiply the bound by $4^k$ and use $4^{2k}\le2^{p-1}$, $T\ge6^p$ and $M-2k-2\le-1$. The resulting upper bound is at most $4(2^{5/4}/6)^p<1$.

The sum has denominator at most $4^k$. For $k\ge2$ or $k=1$ and $M$ even, its final term has negative 2-adic valuation strictly smaller than all previous ones. Thus the sum is nonintegral and no integer lies within the stated error. The remaining cases are $p=3,7$. Then the sum is integral, so a square would require exact equality. At three the difference of the original factor from the squared sum is $-3Q$, and at seven it is $7T^2/4-7Q$, both nonzero.

**Removing the possible old prime.** For $a=1$ only $p=3$ is possible. In this case $A=T^2+3$ and $A/3\equiv5\pmod8$, since $3\mid T$ and $v_2(T)=1$. For $a\ge2$ we have $Q=1$ and $A\equiv1\pmod8$ by evaluating the integer polynomial in $T^2$ at $T=2$. Thus a remaining failure requires $p\equiv1\pmod8$ and $p\mid V_{2^{a-1}}$ by the order test. At $a=2,3$ the traces are $38=2\cdot19$ and $1442=2\cdot7\cdot103$, ruling out this possibility. This completes the table.

The argument leaves mixed odd prime divisors and many single-prime levels unresolved. The use of Chen–Voutier is an application of an existing theorem. The coefficient calculation is related to the earlier large-index estimates in the Pell project. This is an internal draft for review with no end-to-end formalization. The project used Astra 6.3 extensively. ChatGPT and Codex assisted with these arguments and computations.
