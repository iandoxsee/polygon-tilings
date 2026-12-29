# The neighboring Jacobi tests at doubled exponents

**Proposed proof for review.** In particular this completes the case of **three distinct odd primes**, assuming the earlier reductions. For $n=p_1p_2q$ or $2p_1p_2q$ with $p_1<p_2<q$ odd primes, a witness exists for all coprime nonzero $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$. Here a witness is a prime outside the discriminant dividing $U_n$ to odd order for the first time. The [factor-of-three argument](triple.md) already excludes $p_1>3$.

**Relation to earlier work here.** The [filtered proof](trifast.md) already treats $3pq$ and $6pq$ by computer-assisted elimination. Together with [the factor-of-three argument](triple.md) it already gives the three-prime conclusion. Here we avoid that finite elimination. The extra restrictions on $q,h,D$ apply to composite $h$ with arbitrarily many primes.

![The two possible signs of the returning prime lead to incompatible tests at a cofactor 3s.](shifted-jacobi.svg)

Assume the hypotheses of [the squarefree draft](sqfree.md) and absence of a witness. By [the triple argument](triple.md), suppose $h=3m$ is composite, so $m>1$. The conclusions below are

* $q\equiv5\pmod8$ is impossible, using just one additional input, the level-3 exclusion $a\not\equiv1\pmod3$.
* $h=3s$ with $s>3$ prime is impossible.
* In every surviving case $h\equiv1\pmod4$, and every prime divisor of $D=(q-e)/(2h)$ is $1\bmod4$, where $e=-(-1/q)$.
* If $q\equiv3\pmod4$, every prime divisor of $(q-1)/(2h)$ is $1\bmod12$.

The idea is to use the primes of $V_{2d}$. Here $\gamma^q$ is $-\gamma$ or $-\gamma^{-1}$. The new sign produces the product of two complementary cyclotomic factors. A second use of reciprocity brings their real signs into the calculation.

## The reciprocity identity

Take $P>0$, $e=-(-1/q)$, $k=(q-e)/2=Dh$ odd, $j=k+e$ even. Keep $H=2^bh$, $n=Hq$, $\xi$ and $\theta$ as in the earlier drafts. Thus $b=0,1$, $\theta=\arccos(P/(2\sqrt Q))$ and $\xi$ is $\theta$ or $\pi/2-\theta$ respectively. Here $D$ is odd by definition of $e$, and $3\nmid D$ by the [factor-of-three argument](triple.md). Write
$$
 A=A_h,\quad B=A_{2h},\quad T=AB,\quad Z_d=V_{2d},\quad s(X)=\operatorname{sgn} X.
$$
By lifting the two roots modulo 8 as in the squarefree draft, $A,B\equiv3\pmod4$, $T\equiv5\pmod8$ and $Z_d\equiv1\pmod4$. Take $d$ with $k/d$ or $j/d$ an odd integer. Then
$$
 (eq/|Z_d|)=(T/|Z_d|)=(Z_d/|T|)\times
 \begin{cases}1&T>0,\\s(Z_d)&T<0.\end{cases} \tag{1}
$$
All symbols are Jacobi symbols, including the convention of value 1 for denominator 1. The second equality is quadratic reciprocity applied with both signs tracked.

Indeed at an odd prime $\ell\mid Z_d$, the roots are nonzero and distinct since $\gamma^{2d}=-1$. Its order is divisible by 4, excluding the orders attached to $A,B,A_n$, even when $\ell$ divides the index. In particular $\ell\ne q$. We have $\gamma^q=-\gamma^{\pm1}$. For $F(X)=X^{-\varphi(h)/2}\Phi_H(X)$ we have $F(X^{-1})=F(X)$, and
$$
 A_n=Q^{(q-1)\varphi(h)/2} F(\gamma^q)/F(\gamma)
 \pmod\ell.
$$
All normalized values here lie in the prime field by symmetry. The exponent is even. Also $\varphi(h)/2$ is even, so
$F(\gamma)F(-\gamma)=T/Q^{\varphi(h)}$. The square classes of $A_n$ and $T$ therefore agree. Since $A_n=eq z^2$, this gives (1).

## Three exact evaluations

Set $a_0=s(A), b_0=s(B), z_d=s(Z_d)$. Then
$$
 (Z_h/|T|)=-b_0,\qquad
 (Z_m/|T|)=a_0,\qquad
 (Z_j/|T|)=b_0\begin{cases}1&T>0,\\z_1&T<0.\end{cases} \tag{2}
$$
To see this, $(-1/|A|)=-a_0$, $(-1/|B|)=-b_0$ and $(2/|T|)=(Q/|T|)=-1$. For the last symbol write $Q=2t$ and use $(t/|T|)=(T/t)=1$, by reduction at primes of $t$.

At primes of $A$ we have $\gamma^h=1$ and at primes of $B$ we have $\gamma^h=-1$. Thus $Z_h$ reduces respectively to $2Q^h,-2Q^h$. For $Z_m$ the respective values are $-Q^m,Q^m$, since $\gamma^m$ has order 3 or 6. The exceptional prime 3 gives the same values since $2\equiv-1\pmod3$. Finally $Z_j$ reduces to $Q^k Z_1,-Q^k Z_1$, since $D$ is odd. This proves (2), using $(T/|Z_1|)=1$ because $F(-\gamma)=F(\gamma)$ in the residue fields at the primes of $Z_1$, as seen at $\gamma^2=-1$, where $\gamma^q=\gamma^{\pm1}$ and also $-\gamma=\gamma^{-1}$.

In the other direction put $C_i=s(\cos(2i\xi))$, $\delta=(2/q)$. Then
$$
\begin{array}{c|ccc}
 & (eq/|Z_h|)&(eq/|Z_m|)&(eq/|Z_j|)\\\hline
 e=1&-1&-1&1\\
 e=-1&\delta C_h&C_m&C_j C_1
\end{array} \tag{3}
$$
Indeed $(eq/|Z_d|)$ equals $(Z_d/q)$ for $e=1$ and $z_d(Z_d/q)$ for $e=-1$. At $q$ use the same reductions as above, choosing the first or second according to $b=0,1$. Here $(Q/q)=(-1)^b$ and $(Z_1/q)$ is $1$ or $z_1$ by the squarefree character test at primes of $V_2$ (order 4). Also $z_d=(-1)^{bd} C_d$.

In particular the last entry for $e=1$ uses $Z_j\equiv(-1)^b Q^k Z_1\bmod q$. The two factors $(-1)^b$ in its character cancel since $q\equiv3\bmod4$ and $k$ is odd.

## Consequences for the angles

Use $L=s(A_H)$ and $M=s(A_{2^{1-b}h})$. These are the signs of the factors at the angle $\xi$ with indices $h$ and $2h$ respectively. Reflection interchanges the two factors because the half degree is even.

If $e=1$, the first two columns would force $b_0=1,a_0=-1$ if $T>0$. Thus $T<0$ and (1)–(3) give
$$
 C_h=C_m,\qquad L=-C_m,\qquad M=C_m.
$$
If $e=-1$, the second and third columns would force $a_0=(-1)^b,b_0=(-1)^b$ if $T<0$. Thus $T>0$ and
$$
 L=M=C_m=C_j C_1,\qquad C_h=-\delta C_m.
$$

Put $v=\{m\xi/\pi\}$. Equality $C_h=C_m$ is equivalent to $|\cos(2m\xi)|>\sqrt3/2$ by the triple-angle formula. Thus $v$ is within $1/12$ of $0,1/2$ or 1. The middle alternative makes $\lfloor h\xi/\pi\rfloor\equiv1\pmod3$, excluded by the [level-3 test](pair_span.md#1-the-common-system). Explicitly, take retained divisor 3 with omitted factor $m>1$. The only nonidentity multiplier is 2 and its target is one, as negation interchanges the two unit residues. At $a\equiv1\bmod3$ both floor coefficients vanish. The cutoff is $a=\lfloor h\xi/\pi\rfloor$ by [the position calculation](realization.md). In particular if $q\equiv5\pmod8$, the first and last alternatives contradict
$s(\cos(h\xi)/\cos(m\xi))=\delta=-1$ from the triple argument.

If $q\equiv1\pmod8$, that last sign is positive, so $v<1/6$ or $v>5/6$. Hence $C_m=1$ and $C_j=C_1$. With $x=j\xi\bmod\pi$, the adjacent-angle inequalities give $0<x<\pi/2$ and $x+\xi>\pi/2$. Equal signs of $\cos(2x)$ and $\cos(2\xi)$ require both $x,\xi>\pi/4$.

## Removing the entire case $h=3s$

For prime $s=m>3$, put $Y(t)=\sin(3t)/\sin(t)$ and $X(t)=\cos(3t)/\cos(t)$. Then
$$
 L=s(Y(m\xi)/Y(\xi)),\qquad M=s(X(m\xi)/X(\xi)).
$$
These follow by factoring $U_{3s}/U_s$ and $V_{3s}/V_s$. In both remaining branches $v<1/6$ or $v>5/6$, so $X(m\xi),Y(m\xi)$ are positive. For $e=1$ this gives $Y(\xi)<0<X(\xi)$, impossible since $Y-X=2$. For $e=-1$ this gives $X(\xi)>0$, contradicting $\xi>\pi/4$. This completes the proposed exclusion.

## A constraint on the auxiliary primes

If $e=1$ and $r\mid D$, the quotient $U_{2rm}/U_{2m}$ is 1 modulo 4. Its primes satisfy the squarefree character test since the ratio has order dividing $2rm$ and $3\nmid D$. At $q$ this quotient is $Q^{m(r-1)}$ times $1$ or $-1$ according as $r\equiv1$ or $-1\pmod3$, by $\gamma^m$ of order 3 or 6. Since $(-1/q)=-1$ we need $r\equiv1\pmod3$. The earlier $1\bmod4$ condition gives the claimed assertion.

For $e=-1$, now $q\equiv1\pmod8$. We show that every $r\mid D$ satisfies $r\equiv1\pmod4$. Put $W_i=V_i$ for $b=0$ and $W_i=U_i$ for $b=1$. At $q$ the ratio $\gamma^{rm}$ has order 3 or 6 since $r$ is prime to 6. The same calculation as for $W_h/W_m$ in [the triple argument](triple.md) gives
$$
 \operatorname{sgn}\frac{\cos(rh\xi)}{\cos(rm\xi)}=1 .
$$
Indeed $W_{rh}/W_{rm}$ is 1 modulo 4, and its primes satisfy the character test since their reduced orders outside $Q\Delta$ divide $2rh\mid q+1$ and cannot equal $H$. Its residue at $q$ is $-2Q^{rm}$ or $2Q^{rm}$, with character $(-1)^b$. Reflection cancels this sign. Thus $\{rm\xi/\pi\}$ lies below $1/6$ or above $5/6$, also for $r=1$.

At $q$, the quotient $U_{2rm}/U_{2m}$ has the same residue formula as in the preceding branch, but **both signs have character one**. Its prime factors pass the test as $3\nmid rm$. Hence the quotient is positive by [§3, (4)](sqfree.md#3-testing-more-integers). Equivalently $\sin(2rm\xi)/\sin(2m\xi)>0$, since reflection reverses both sine signs. As $\sin(6t)/\sin(2t)>0$ on both intervals just found, we have $\sin(2rh\xi)/\sin(2h\xi)>0$ too. The quotient $U_{2rh}/U_{2h}$ is therefore positive and is 1 modulo 4. Its primes pass the test because any prime of order $H$ dividing it must divide $r$ by the geometric sum, and $eq\equiv1\bmod r$. At $q$ the quotient reduces to $r(\beta^{2h})^{r-1}$ with $\beta^{2h}=(-1)^b Q^h$. Consequently $1=(r/q)=\chi_4(r)$.

Taking $r=D$ gives $D\equiv1\pmod4$, hence $h\equiv1\pmod4$ since $Dh=(q+1)/2$. Equation (2) of [the triple argument](triple.md) now forces $a\equiv2\pmod3$. The other branch already has $h\equiv1\pmod4$ by [§4](sqfree.md#4-two-adjacent-exponents).

## Verification and limits

The [audit](audit_shifted.py) evaluates the cyclotomic factors and Jacobi symbols directly on 112 parameter sets, five exponents and both index parities. A separate check of (3) uses 96 cases with the correct first appearance of $q$ and the required character for $Z_1$. These cover $q\equiv1,3,5\bmod8$ and both values of $b$. An initial expression for the last entry when $e=1$ missed a cancelling sign. The corrected value is one. The audit also checks the auxiliary quotient residues, including seven tests with $q\equiv1\bmod8$ and $r\equiv2\bmod3$ where the negative residue factor has positive quadratic character. The exclusion in this branch uses the first two columns only.

The argument relies on the earlier [squarefree](sqfree.md), [factor-of-three](triple.md) and [level-3](pair_span.md) inputs. It does not prove the unrestricted $3s$ linear conjecture. For composite $m$ the final expressions for $L,M$ involve several divisors, so the last contradiction need not follow. For example $h=3\cdot101\cdot103$, $q=62417$, $b=0$, $\xi/\pi=22/61$ pass the sign checks in the script, including the sign of $A_n$ and the cutoff residue. This is a model of selected inequalities only. A rational angle ratio cannot represent the nontorsion Lucas ratio. No Lean certification is claimed for the new Jacobi comparison.

~~~sh
python3 -B audit_shifted.py
~~~

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, verification and exposition. Draft for independent review.
