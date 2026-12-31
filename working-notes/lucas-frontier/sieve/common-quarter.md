# One odd-index test across the powers of two

[Sign calculation in Lean](QuarterTurns.lean) · [Sign checks](audit_turns.py) · [Sequence checks](audit_common_quarter.py) · [A second test when this one cancels](dyadic-budget.md)

**Research draft for independent review.** Ian Doxsee used Astra 6.3 extensively in this research. The sign calculations have partial Lean verification. The number theory and the combined theorem are written arguments. We use the [real return argument](return-rank.md) and the [quarter-period obstruction](../missing-two.md), both with their earlier dependencies.

Let $P,Q$ be coprime nonzero integers with $\Delta=P^2-4Q>0$. In $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$, a witness at $n$ is a prime outside $\Delta$ first dividing at $n$ with odd valuation. [Granville, §7](https://arxiv.org/abs/1212.6306) asks for a witness at every sufficiently large index for a fixed sequence. Here we give a common **sufficient** test at individual indices, including all multiples of a specified integer.

Use $n=2^a m\ge13$ with $m$ odd. For a positive rational number, its odd squarefree part is the product of the odd primes of odd valuation, including negative valuations. Define $D$ to be the odd squarefree part of $C^2$ in the following table, taking $C>0$.

| Coefficients | $C^2$ | Progression covered here |
|---|---:|---|
| $4\mid P,\ Q>0$ | $P^2/Q$ | All multiples of $D$ |
| $P\equiv2\bmod4,\ Q<0,\ Q\equiv1\bmod4$ | $\Delta/(-Q)$ | All multiples of $D$ |
| $P\equiv2\bmod4,\ Q<0,\ Q\equiv3\bmod4$ | $\Delta/(-Q)$ | All multiples of $4D$ with $m>1$ |

In row one $Q$ is odd. In rows two and three write $A=P^2/4-Q$ and $B=-Q$, so $C^2=4A/B$ and $D$ is the odd squarefree part of $AB$. In every row $C>2$. Throughout, the threshold 13 applies. For $D=1$ in the first row use the earlier [odd](../even/all-odd.md) and [even](../even-indices.md) drafts.

**What changed?** For example the [earlier negative case](../twisted-quarter.md) at $(P,Q)=(2,-7)$ used step 56. Here $A=8,\ B=7$ and the step is 7. At 14 the final factor is $V_7/V_1=5993=13\cdot461$. Both primes occur once. The earlier [positive case](../four-d.md) used step $8D$ for $D\equiv3\bmod4$, with odd multiples handled [separately](../missing-two.md). We include the intermediate powers of two. For $D\equiv1\bmod4$ the earlier positive progression already follows from the [odd](../quadratic.md) and [even](../even-quadratic.md) drafts.

![At (2,-7), the step changes from 56 to 7 above the threshold](common-quarter.svg)

## A stronger assertion when $D$ does not divide the index

Take $m>3$ and in row three require $4\mid n$. Put $S=\{\ell:\ell\mid D,\ \ell\nmid m\}$, with $\ell$ prime. Over the bits modulo two define
$$
 T_m(x,u)=\sum_{m/4<j<m/2,\ (j,m)=1}
       (\lfloor jxu/m\rfloor-\lfloor jx/m\rfloor),\qquad
 \delta_t f(x)=f(tx)+f(x).
$$
Here $x$ is arbitrary modulo $m$, and $u$ is an odd positive unit modulo $m$. We claim a witness whenever, for some $x,u$,
$$
              \delta_2\prod_{\ell\in S}\delta_\ell\, T_m(x,u)=1. \tag{1}
$$
In particular, a **single test** at $m$ works at every allowed $2^a m$. At $(4,3)$ and $m=7$, for example, only the coefficient prime 3 is missing. Conversely if $m=5$, then $3=-2$ modulo 5 and the test is identically zero since $4=-1$ and $T$ is even in $x$. See the [second argument](dyadic-budget.md) for this cancellation.

## 1. A real factor with a changing sign

Put $k=n$ in row one. In rows two and three replace $k$ by the order of minus a primitive $n$th root. This interchanges $m$ and $2m$ and fixes orders divisible by four. Use $M=m$ if $k$ is odd and $M=2k$ otherwise, so $M=2^b m$ with $b=0,2$ or $b\ge3$. Write
$$
 s=\prod_{\ell\in S}\ell,\quad L=2^{\max(b,3)}ms,\quad
 K_j=\mathbb Q(\zeta_j)^+,\quad
 \xi=\zeta_M+\zeta_M^{-1},\quad R=1+C/\xi.
$$
Here $m>1$, $\zeta_j=\exp(2\pi i/j)$ and $C\in K_L$ by the quadratic conductor formula. Write $v=\zeta_M^2$ in row one and $v=-\zeta_M^2$ otherwise. It has order $n$. The block
$$
 Z=P^2-Q(2+v+v^{-1})=|Q|(C^2-\xi^2)
$$
has norm from $K_n$ equal to $\Phi_n(\alpha,\beta)$, the homogeneous cyclotomic factor of the roots $\alpha,\beta$, by pairing inverses. Also $\xi^2-2$ generates the integer ring of $K_n$ up to a sign in the generator.

Suppose there is no witness. Any odd prime $r$ of this norm misses $Q$ and determines the residue of the generator uniquely in the prime field. Hence one prime of degree one contributes, with the entire norm valuation. The reduced root ratio has order $n/r^{v_r(n)}$ by cyclotomic reduction. Outside $n$ this gives a first prime away from $\Delta$ with the full valuation in $U_n$, hence even. If $r\mid n$ and the reduced order exceeds two, [the return argument](return-rank.md) excludes failure. The only remaining possibility has $m=p^j$ and $n=m$ or $2m$, with $r=p$.

At odd places where $\xi$ is a unit, poles of $R$ have valuations constant over each rational prime. Where $C$ is integral the two factors $1\pm C/\xi$ cannot vanish together and their product is $-Z/(|Q|\xi^2)$. At $r\mid Q$, $C$ has negative valuation by coprimality. Thus all other valuations are even except possibly the prime just described. The trace is a unit since $-\zeta_M^2$ has order with at least two prime divisors, except at $b=2,\ m=p^j$ where the order is $p^j$. In the latter case $\xi$ has valuation one in the full cyclotomic field over $p$. If $C$ has positive valuation there it is at least $\varphi(p^j)/2>1$ since $n\ge13$. Otherwise $C/\xi$ has negative valuation. So the valuations of $R$ over $p$ are uniform also in this case. At two $\xi$ is always a unit.

## 2. Pairing with units

Use the real cyclotomic unit
$$
 E_L(x,u)=\zeta_L^{x(1-u)/2}(1-\zeta_L^{xu})/(1-\zeta_L^x)
$$
with $x$ odd and prime to $s$, $m\nmid x$, and $u$ a positive unit modulo $L$. It is a unit by the geometric sum and its inverse multiplier. The sign bit at $j$ is $\lfloor jxu/L\rfloor-\lfloor jx/L\rfloor$ by the sine formula. Pair sign words by summing products of bits over real embeddings.

We record the norm computation used below. Removing an odd prime $\ell$ of $s$ from the level $t\ell$ gives
$$
 N_{K_{t\ell}/K_t} E_{t\ell}(x,u)
       = E_t(x,u)/E_t(\ell^{-1}x,u).
$$
Indeed the full list of $\ell$ lifts multiplies to the first term, and deleting the unique nonunit lift supplies the denominator. The monomial exponents give the same identity since $\ell$ is odd. At $2^c m$, $c\ge2$, the norm to $K_m$ evaluated at the class $j=m-2i$ is
$$
 \cos(\pi ixu/m)/\cos(\pi ix/m)=E_m(2ix,u)/E_m(ix,u).
$$
Here the lifts are $j+2mt$, $0\le t<2^{c-1}$. Multiplying the geometric factors leaves level $2m$, and the monomial contributes $(-1)^{x(1-u)/2}$, cancelling the sign from replacing sines by cosines. This proves in particular that the full norm is positive. These formulas also show that all $x\bmod m$ other than zero can be used by CRT.

For $b\ge2$ pair $hR/R$ with $E_L$ by quadratic Hilbert reciprocity, for an automorphism $h$ of $K_L$. By §1 every odd valuation of the quotient is even. At two in rows one and two, $v_2(C)\ge2$ with $v_2(2)=1$. Thus the quotient is 1 modulo four, so its dyadic symbol against any unit is trivial by the unramified quadratic equation. In row three $v_2(C)=3/2$ and we only use the first turn $h=1+M/4$ modulo $M$, lifted to a unit at $L$. It sends $\zeta_M$ to $i\zeta_M$, where here $i=\sqrt{-1}$. Thus $h\xi-\xi$ has valuation at least $1/2$, as does $h\xi+\xi$. Since $hC=\pm C$, the quotient is again 1 modulo four.

The sign of $R$ is the sign of $C/\xi$ because $C>2$ in magnitude at every embedding. The character from $C$ in $hR/R$ contributes a constant bit which pairs to zero by norm positivity. Consequently the difference under $h$ of the word
$$
        Q_M(j)=[\cos(2\pi j/M)<0]
$$
pairs to zero with every such $E_L$. The space of words pairing to zero is closed under translation since translating a test just changes $x$. This permits further differences without a new local calculation.

## 3. Turning through a quarter until only the odd level remains

For $b=2$ take $h=1\bmod4,\ h=2\bmod m$, lifted prime to $s$. Write $\zeta_{4m}=i^t\zeta_m^w$ with $t$ odd and $4w=1\bmod m$. The trace is a fixed signed multiple of $\sin(2\pi wj/m)$ on representatives $j=1\bmod4$. Its translate doubles the angle. The ratio has the sign of $\cos(2\pi wj/m)$ by double-angle. Thus the word is $Q_m(wj)$.

For $b\ge3$ put $W_H(j)=[\sin(2\pi j/H)<0]+[j=3\bmod4]$. For $H=2^c m$, $c\ge3$, use $h_H=1+H/4$, lifted to a unit of $L$. Up to constant bits,
$$
 \delta_{h_H} Q_H=W_{H/2},\qquad \delta_{h_H}W_H=W_{H/2}.
$$
Indeed the angle advances by $j$ quarters. Multiplying the two cosines gives $-(-1)^{(j-1)/2}\sin(2\theta)/2$, and multiplying the two sines gives the same expression with the initial minus removed. The character difference in $W_H$ is constant. No quadrant boundary occurs because $m>1$ and the labels are units. [Lean](QuarterTurns.lean) checks the sign rules on quadrants, the last parity rule below and the induction given translation stability and the first arithmetic pairing.

Start at $M$ and iterate down to $W_{4m}$. Adding $2m$ to the label flips both bits, so this word descends to $K_m$. At $j=m-2i$ with $0<i<m/2$ it is $[m=3\bmod4]+i\bmod2$. The parity of $i$ is $Q_m(i/2)$, dividing modulo $m$. Thus both cases give the same quarter word up to translation and a constant.

Norming the test down to $K_m$ now gives zero for the left side of (1). The two cosine-ratio terms pair with the word to give $T_m(4x,u)+T_m(2x,u)$, and each outside prime contributes $\delta_{\ell^{-1}}$. Inverting a multiplier just translates the difference. All required classes of $u$ lift by CRT.

## 4. When $b=0$

When $S$ is empty, row one at odd indices is covered by the square, [odd quadratic](../quadratic.md) and [missing two](../missing-two.md) arguments. The second row here has $n=2m$. We give details for it and for either row with $S$ nonempty.

Use $L=8ms$ and pair $R$ itself with $E_L$. The dyadic comparison holds as before. We need to remove both the character bit $\chi(j)$ from the sign of $C$ and the uniform valuations from the poles. Write $\chi$ additively. Suppose first that $ms$ has at least two distinct primes.

* At a pole prime outside $L$ the aggregate symbol is trivial by the positive norm of $E_L$ and unramified reduction. At a pole prime $r\mid L$ remove its entire power, leaving $8v$ with $v>1$. The extension to $K_L$ from $K_{8v}$ is totally ramified there by cyclotomic inertia. The unit reduces to a conjugate of $E_{8v}(x,u)$. Its full norm is positive as in §2, even if $v\mid x$, since then it comes from $K_8$ with even relative degree. Taking finite-field norms gives the trivial product again.
* If $\chi$ factors through $m$, then $s=1$. In the cosine ratio of §2 the two units are conjugate under doubling. Doubling preserves or interchanges the two character sets. The sign over the selected set consequently vanishes since $E_m(x,u)$ has positive norm for $m$ with at least two distinct primes. For unit $x$ this last sign is the permutation sign of multiplication by $u$ on the full unit set, by pairing the opposite values of $\zeta_m^{-j/2}(1-\zeta_m^j)$. Each prime-power permutation is repeated evenly. For nonunit $x$ descend to $m/(m,x)$, with even multiplicity if a prime disappears.
* Otherwise arrange $\chi(u)=0$ using a missing odd prime or the component modulo eight. This leaves $u\bmod m$ free. For unit $x$ use the two lifts of each real embedding in $(\mathbb Z/2L)^\times/\langle L-1\rangle$. They have opposite values of $\sin(\pi j/L)$, and multiplication by $u$ preserves each character set. The required product sign is the permutation sign there, since permutations of whole pairs are even. Multiplication by $x$ may interchange the two sets. Each has size $2\varphi(ms)$ and the cycle length divides the lcm of 4 and the $\varphi(r^e)$ for prime powers exactly dividing $ms$. The quotient is even since at least two odd primes occur. For nonunit $x$ descend to $L/(L,x)$. If no prime disappears the character descends and the same proof works. If a prime disappears, a fiber is even and either the character descends or it selects exactly half of each fiber. In the latter case use full norm positivity at the reduced level, whose odd part exceeds one.
* An old prime is possible only at $m=p^j$, thus $s>1$ here. A zero over $p$ would give $C^2\equiv4$ since $\xi$ reduces to 2. Hence $p$ does not occur in the quadratic conductor. Choose $u=1\bmod 16s$ while leaving its class modulo $m$ free. This kills the character on $u$ and makes $E_L$ reduce to one over $p$.

It remains to handle row two with $s=1,\ m=p^j$. Here $B=-Q\equiv3\bmod4$, so $p\equiv3\bmod4$ divides $B$ to odd order by $(A,B)=1$. No old $p$ occurs. The square class of $A/B$ is $p$ or $2p$. Choose $u$ equal to $+1$ modulo 16 for a square modulo $p$ and $-1$ otherwise. Then $\chi(u)=0$ by quadratic reciprocity. The character set above has size $2\varphi(m)$, and now the permutation order divides $\varphi(m)$, again giving positive sign. This works after descent to any remaining positive power of $p$. The pole over $p$ has trivial contribution because $E_8(x,u)=\pm1$ and has norm $+1$ in either case. Other pole primes are unramified.

Thus only $Q_m$ contributes to the sign pairing. The norm calculation now gives $T_m(x,u)+T_m(x/2,u)$ with the same outside differences, proving (1) by rescaling.

## 5. Removing the test on multiples of $D$

For $S$ empty and $m>3$, failure makes doubling a quarter period. Take $d=\operatorname{rad}(m)$ except keep $d=9$ for powers of three. Putting $x=(m/d)y$ gives $T_m(x,u)=T_d(y,u)$. The summand on units is invariant under reflection and periodic modulo $d$. Complete periods cancel and the remaining interval is the same quarter or its reflection according as $m/d$ is 1 or 3 modulo four. At 9 use $y=1,u=7$, where only $j=4$ occurs. At squarefree composite $d$ apply [QuarterTwo.no_period_all](../../lean/FirstPrimes/QuarterTwoThree.lean), using the odd lift $d+2$. At a prime $d\ge5$ apply [the doubling contradiction](../missing-two.md#4-prime-level), which depends on the written path argument.

If $m=3$ and $n\ge13$, then $b\ge4$. With $s=1$ stop the turns at $W_{24}$ and test $E_M(1,5)$. Its norm down to $K_{24}$ is $E_{24}(1,5)$ by multiplying the dyadic lifts, with positive monomial sign since $5=1\bmod4$. On $1,5,7,11$ the word is $0,0,1,1$ and the floors are $0,1,1,2$, giving an odd pairing. For $m=1$ the only claimed case is the earlier square theorem, since row two has $D>1$. This proves the progressions subject to the indicated inputs.

## Checks and limits

With the [research Lean project](../../lean/) and its pinned Mathlib environment, check QuarterTurns.lean and DyadicBudget.lean using Lean 4.24.0. See the [axiom reports](quarter-turns-lean.txt).

Run these commands in this directory with Python 3.10 or later.

~~~sh
python3 audit_turns.py
python3 audit_common_quarter.py
~~~

The first script checked 50 iterations and 2,715 full lists of real signs against the projection formula. The second used the recurrence directly at 126,083 inputs with positive even $P\le36$, odd $|Q|\le39$ and $13\le n\le640$, including the alternative bound. It strips all powers of discriminant primes and of primes shared with $U_{n/p}$ for primes $p\mid n$, then requires a nonsquare remainder. These tests do not establish a tail or verify the Hilbert-symbol argument.

For the [coefficient census](../census/), pass the extracted pairs.csv as an optional argument to audit_common_quarter.py. Among 787,848 signed inputs coded X (open real-root pairs with even first coefficient), the rows here apply to 188,090, 101,254 and 101,428 respectively. Their total of 390,772 counts pairs with a progression, including some previously covered progressions.

The criterion can vanish, and for $D>1$ the progression alone leaves infinitely many indices. The calculation does not increase the count of entire tails in the [coefficient census](../census/).
