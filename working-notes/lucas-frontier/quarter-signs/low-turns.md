# Negative Q, with zero or one factor of two in the index

This paper draft extends row C of [Peeling](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/peeling.md). It uses the written [Return](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/return-rank.md), [Common quarter](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/common-quarter.md) and [Critical quarter](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/critical-quarter.md) arguments at a526915. No Lean verification is claimed.

## 1. Result

Let $P=2h$ with $h$ odd, $Q=-B$ with $B>0$ and $B\equiv1\pmod4$, and $\gcd(P,Q)=1$. Put
$$
 A=h^2+B,\qquad C=2\sqrt{A/B},\qquad D=\operatorname{sf}_{\rm odd}(AB),
$$
where $\operatorname{sf}_{\rm odd}$ multiplies the odd primes of odd valuation. Thus $v_2(A)=1$ and $C>2$. Write $n=2^a m\ge13$, $m>3$ odd, and let $s$ be the product of the primes of $D$ missing from $m$. For an odd positive unit $u$ modulo $m$ set
$$
 T_m(x,u)=\sum_{m/4<j<m/2,\ \gcd(j,m)=1}
 \left(\lfloor jxu/m\rfloor-\lfloor jx/m\rfloor\right)\pmod2,
 \quad F=\prod_{\ell\mid s}\delta_\ell T_m,
$$
with primes in the product, $\sigma_r f(x)=f(rx)$ and $\delta_r=1+\sigma_r$ over the binary field. A nonzero value of the following test gives a prime outside $P^2-4Q$ first dividing the Lucas sequence at $n$ and occurring there to odd valuation.

| Index | Test | Sufficient weaker test |
|---|---|---|
| $n=m$ | $(1+\sigma_2+\sigma_4)F$ | $\delta_8 F$ |
| $n=2m$ | $\delta_4 F$ | $\delta_4 F$ |
| $4\mid n$ | $\delta_2 F$ (Common quarter) | $\delta_4 F$ |

The first two rows are new comparisons. Multiplying the first operator by $1+\sigma_2$ gives $1+\sigma_8$. The tests at $m$ admit projection to the radical $d$ via $x=(m/d)y$, using the same folding argument as [the proof at three, §5](q3.md). This gives a reduction for the full row C, with extra operators in the two formerly missing cases. It does not establish that these tests always pass.

## 2. The element and exceptional places

Set $t=ms$, $K=\mathbb Q(\zeta_{8t})^+$, $w=\zeta_m$, $\theta=\zeta_8$, $i=\theta^2$. Take $X=iw$ if $a=0$ and $X=w$ if $a=1$. Then $-X^2$ is a primitive $n$th root. Put
$$
 \xi=X+X^{-1},\quad W=(\xi+C)/(\xi+2).
$$
The conductor of $\mathbb Q(C)$ is $8D$ since its square class is $2D$. Every embedding gives $|C|>2$, so the sign of $W$ is the corresponding quadratic character $\chi$. The denominator is a unit since $-X$ has order with at least two distinct prime factors. At two, $\xi$ is a unit.

Suppose the Lucas witness is absent. The identity
$$
 B(C^2-\xi^2)=P^2-Q(2-X^2-X^{-2})
$$
and the order argument of Common quarter §1 imply even odd-place valuations of this block except possibly over $p$ when $m=p^j$. Indeed a prime divisor of its norm misses $Q$ and fixes the residue of the integral generator $2-\xi^2$ of the real cyclotomic field of level $n$. One degree-one prime accounts for the full valuation. Outside the index this is exactly the primitive valuation and inside the index a reduced order greater than two invokes Return. The evenness persists in $K$. The factors $C\pm\xi$ cannot vanish together away from primes of $B$ unless $\xi$ vanishes. The poles at primes of $B$ are uniform.

For $m=p^j$, $a=0$, the trace $\xi$ has valuation one in the full field above $p$ because $1-w^2$ does. A positive valuation of $C$ is at least $\varphi(m)/2>1$, giving uniform valuation of $W$ there as well. For $a=1$ a nonuniform zero requires $p\mid P$, by the block identity and $w\equiv1$ there. Then $p\nmid D$ and $s=D$.

## 3. Multipliers and signs

Choose $x$ odd, prime to $s$ and nonzero modulo $m$, and $u$ a positive odd unit at level $8t$, with prescribed arbitrary class in $(\mathbb Z/m)^\times$. Pair $W$ with
$$
 E_{8t}(x,u)=\zeta_{8t}^{x(1-u)/2}(1-\zeta_{8t}^{xu})/(1-\zeta_{8t}^x).
$$
Choose $u\equiv1\pmod4$ and $\chi(u)=1$. For $s>1$ choose $u\equiv1\pmod{16}$ and adjust the component at a missing prime. In the nonuniform zero case of §2 choose $u\equiv1\pmod{16s}$, which kills the whole character since $D=s$, and gives reduction one for the sine unit at $p$. Its denominator remains a unit because $x$ is odd. If $s=1$ use $u\equiv1$ or $5\pmod{16}$ to set the character, since the dyadic part has conductor eight. Always take 1 when $D=1$.

The following small point is needed for the choice 5. **$D$ cannot be a single prime $p\equiv3\pmod4$.** The odd parts of $A$ and $B$ are coprime. If the odd squarefree part of $B$ were $p$ this would contradict $B\equiv1\pmod4$. Otherwise $B$ is a square and $p\mid h^2+B$, impossible since $p\nmid B$ and $-1$ is a nonsquare. Thus when $t$ is a power of a prime $3\bmod4$ the choice 1 always works.

To see the product of signs of $E_{8t}$ on $\chi=-1$ is positive, first assume $x$ a unit. As in Critical quarter §4 the two opposite lifts of each real place in $(\mathbb Z/16t)^\times/\langle 8t-1\rangle$ have opposite sine signs. The desired product is the permutation sign on a character coset under multiplication by $u$. The coset has size $2\varphi(t)$ and the order divides $\varphi(t)$: if $u=5\bmod16$ then $4\mid\varphi(t)$ by the preceding paragraph. Thus the sign is positive. For nonunit $x$ pass to the reduced odd level $t'=t/\gcd(x,t)>1$. If the character descends, then $D\mid t'$ and the same reasoning applies. Otherwise half of each fiber is selected and the full lower norm is positive by Common quarter §2.

At a rational prime with uniform valuations, the product of odd symbols is trivial by positive full norm and finite-field norms outside the conductor. Inside the conductor remove its whole prime power. This part is totally ramified in the real field since the complementary level contains 8. The unit reduces to a conjugate of its version at $8t'$ for the remaining odd level $t'$. If $t'>1$ the norm is positive as before, or by even relative degree over level 8 if $t'\mid x$. For $t'=1$ the remaining unit is at 8, of norm $\pm1$. The sign is immaterial when $p\equiv1\pmod4$, since $-1$ is square modulo $p$. Otherwise $u\equiv1\pmod{16}$ gives the unit 1. Together with §2 this disposes of every odd place.

## 4. The two dyadic digits

Use the valuation with $v(2)=4$ and compute as in Critical quarter §2. The full cyclotomic extension above $K$ is unramified or split at two, and $K$ is totally ramified of degree four above the odd real level $t$. Set
$$
 \pi=\theta-1,\qquad \lambda=\frac{\theta w+\theta^{-1}w^{-1}}{w+w^{-1}}-1.
$$
Then $\lambda=\pi+O(\pi^2)$ is real. Write $b=1/(w+w^{-1})$ in the residue field and lift it and its iterated square roots from the unramified real odd level. In Critical quarter notation these are $b_s,b_{s/2},b_{s/4}$.

We have
$$
 2/\pi^4\equiv1\pmod{\pi^2},\qquad
 \sqrt2=\theta+\theta^{-1}\equiv\pi^2+\pi^3\pmod{\pi^4},
 \qquad C/(2\sqrt2)\equiv1\pmod{\pi^2}.
$$
The first two follow by expansion using $\theta^4=-1$. For the third, the square of the ratio is $A/(2B)$, an odd rational unit. The two differences of the ratio with $\pm1$ have product of valuation at least four and differ by two of valuation four, forcing both valuations at least two. With $j=1-a$ we also have $(\xi+2)^{-1}\equiv b(1+j\pi^2)\pmod{\pi^4}$ since $i\equiv1+\pi^2\pmod{\pi^4}$.

Write $b'=\sqrt b$ for the chosen lift, so $(b')^2-b$ is divisible by two. Removing a square from $W$ gives, modulo $\pi^8$,
$$
 \begin{aligned}
 W&=1+(C-2)/(\xi+2)\equiv 1-2b+2\sqrt2 b-2j b\pi^2,\\
 W/(1+\sqrt2 b')^2
 &\equiv1+2\sqrt2(b+b')+2j b\pi^2\\
 &\equiv1+\lambda^6((1+j)b+b')+\lambda^7(b+b').
 \end{aligned}
$$
Here terms of depth six can change sign and $\pi^6\equiv\lambda^6\pmod{\lambda^8}$ since the exponent is even. Put $Y=(1+j)b+b'$ in the residue field. Divide again by $(1+\lambda^3\sqrt Y)^2$, with the same lift convention. Its cross term is $\lambda^7\sqrt Y$ modulo $\lambda^8$. Thus the resulting depth-seven coefficient is
$$
 b+b'+\sqrt Y=
 \begin{cases}
 b_s+b_{s/2}+b_{s/4},& a=0,\\
 b_s+b_{s/4},&a=1 .
 \end{cases}
$$

By Critical quarter §4, the first digit of the sine unit modulo squares is the odd-level digit $L(E_t(2y,u))$ with $y=x/8\pmod t$, since $(1-u)/2$ is even. The depth-seven and depth-one Hilbert rule of §2 there and global reciprocity now show the absolute residue trace, summed over the dyadic places, of its product with the displayed coefficient is zero. The key identity at the odd level is Critical quarter §2 (1):
$$
 \operatorname{Tr}(b_s L(E_t(2y,u)))=
 \prod_{\ell\mid s}\delta_{\ell^{-1}} T_m(2y,u).
$$
It follows from reciprocity on the odd-level units $w+w^{-1}$ and $E_t(2y,u)$, then norming through the primes of $s$. Replacing $b_s$ by $b_{s/2}$ or $b_{s/4}$ multiplies the argument $2y$ by 2 or 4, respectively. Removing the inverses translates the input by a unit. As $2y$ ranges over all nonzero classes modulo $m$ by CRT, this proves §1.

## 5. Consequence for the rank approach

Let $d=\operatorname{rad}(m)>3$, $N=\varphi(d)/2$, and $b(d)$ be the sign dimension with lower levels of [All levels](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/all-levels.md). The proof there applies with any extra difference multiplier that is a unit at $d$, since projection, translation, adjoints and the cyclic kernel bound require no primality. For odd $n$ a failure implies $\delta_8 F=0$. For twice-odd $n$ it implies $\delta_4 F=0$. The remaining indices already give $\delta_2 F=0$. At the top level the sine double angle identity in All levels §1 inserts one further factor $\delta_2$. Applying the argument after radical projection, and using $\operatorname{ord}_{(\mathbb Z/d)^\times/\pm1}(k)\ge\log(d-1)/\log k$, failure implies
$$
 \left(\frac{2b(d)}{N}-1\right)\log(d-1)
 \le \log(16s).
$$
The bounds before taking the maximum are $\log(16s)$, $\log(8s)$ and $\log(4s)$ respectively. Thus the divergence hypothesis of [Scaling](scaling.md) would give a bounded radical at failure in all of row C, hence an eventual theorem by the project's fixed-support result. The finite-set lemma there with only distinct odd multipliers does not immediately cover this extension.

## 6. Finite checks

[The checker](check_low_turns.py) tested all eligible positive $P\le500$ and negative $Q$ of absolute value at most 500 in this class at $13\le n\le120$ with $4\nmid n$. There were 606,204 successful tests at odd indices and 261,037 at twice-odd indices. Every success gave a witness by removing the discriminant and earlier factors directly from the recurrence. This is a check of the applications, not of the number-field proof.

A separate scan of odd $5\le m\le1000$ gave the following exact list of failed tests at the indicated parameter $D$. The missing set is always determined by $m$. A sign failure does not assert a missing primitive prime.

| $D$ | $a=0$ | $a=1$ |
|---|---|---|
| 1 | 7 | 5, 15 |
| 5 | 7, 9 | 5, 15 |
| 15 | 7, 9, 13 | 5, 15 |

In particular $(P,Q)=(6,-1)$ gives $D=5$ and $(2,-5)$ gives $D=15$. The tables give no assertion at unbounded conductors. The old and new obstructions for the positive square class of 15 concern different operators.
