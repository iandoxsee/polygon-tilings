# A finite criterion for the prime-power sign test

**Proof draft.** Fix any odd prime $r$ and an integer $a\ge2$. Put
$$
 h=r^a,\qquad M=h/r,\qquad r-1=2^u m\quad(m\text{ odd}),
 \qquad t=\omega(m),\qquad L=2^t.
$$
Here $\omega$ counts distinct prime divisors. In the [prescribed-support argument](prescribed-support.md) a sign pattern has to survive multiplication by any number of index primes. We can use the following condition on each such prime $p$.
$$
 p\ne r,\qquad p^{2^u}\not\equiv1\pmod h. \tag{1}
$$
Assume **either** of the following.
* $t\le3$, with no further restriction on $a$.
* $t\ge4$ and $M>(4L-4)^{L/2}/2$.

For $r\equiv3\bmod4$ this gives the filter $p\not\equiv\pm1\bmod h$ on units. For $r\equiv1\bmod4$ it keeps all classes whose order has a nontrivial odd divisor. In particular this allows every $a\ge2$ at $r=61$, where the [earlier criterion](odd-orbit.md) lost 60 unit classes instead of four.

**Lucas consequence.** Take any finite set $S$ of primes satisfying (1) and any integer $B\ge1$. Fix either coefficient of $U_0=0$, $U_1=1$, $U_{j+2}=P U_{j+1}-Q U_j$ to any nonzero integer. Among coprime choices of the other coefficient, a set of natural density one admits a set $\mathcal A$ of primes containing $S$ of relative natural density
$$
 \left(1-\frac{2^u}{\varphi(h)}\right)(1-2^{-B})
$$
such that **every $n\ge3$ supported on $\mathcal A$** has a prime outside $P^2-4Q$ first dividing the sequence at $n$ and occurring there to odd order. As before, exclude zero coefficients and torsion root ratios, only finitely many exclusions for fixed nonzero coefficient. Both discriminant signs are allowed. The set $\mathcal A$ may depend on the sequence.

![The sign test at modulus 3721 keeps all but four unit classes before a separate test for old odd factors.](faithful-lift.svg)

## 1. The mixed difference on the full unit group

Let $\beta(x)$ be the bit indicating that the least nonnegative residue mod $h$ exceeds $h/2$. Write $T_d f(x)=f(dx)$ on residues, and use addition modulo two. Set $k=1+M$, of order $r$. For each prime $v\mid m$ choose $\tau_v$ of order $v$ modulo $h$. Form
$$
 D=(1+T_k)\prod_{v\mid m,\ v\text{ prime}}(1+T_{\tau_v}).
$$
We will prove $D\beta\ne0$ on units. When $r\equiv3\bmod4$, this says that a faithful character occurs in the sign word on opposite pairs. Indeed all chosen shifts are squares, $D$ kills constants, and the sign changes by the constant one under negation on units. On the odd cyclic group of squares the product kills precisely the nonfaithful characters.

For general $r$ there is no need to diagonalize the even-order unit group. If $Df\ne0$ on units and $p$ satisfies (1), then $D(1+T_p)f\ne0$ on units as well. Otherwise $Df$ is invariant under $p$, hence under one of the chosen prime-order shifts, since the unit group is cyclic and the order of $p$ has an odd prime divisor. But $Df$ sums to zero on every orbit of that shift, by cancellation in the corresponding difference. A constant bit with zero sum on an odd orbit must vanish.

The key assertion is that the *initial* mixed difference does not vanish. We prove a slightly more general fact. Let $W$ be any set of $L$ units modulo $h$ distinct up to sign **modulo $r$**. Then
$$
 (1+T_k)\sum_{w\in W}T_w\beta\ne0 \tag{2}
$$
if $L=1$ or $2M>(2\sqrt{L-1})^L$. Our application uses all subset products of the $\tau_v$. These remain distinct modulo $r$ because the reduction kernel is an $r$-group, and no two are negatives because they have odd order.

## 2. Keeping the top digit in the coefficients

Suppose (2) fails. The left side then vanishes at **all** residues since $k$ fixes multiples of $r$. Work over $\overline{\mathbb F}_2$. For each nonidentity $h$th root $X$, geometric summation gives
$$
 \sum_{x\bmod h}\beta(x)X^{2x}=\frac{1}{1+X}.
$$
In fact the exponents start at $h+1$ and increase by two through $2h-2$. Writing $d_w=w^{-1}\bmod h$ and $k^{-1}=1-M\bmod h$, the vanishing gives
$$
 \sum_{w\in W}\left(\frac{1}{1+X^{d_w}}+
 \frac{1}{1+X^{(1-M)d_w}}\right)=0.
$$
The two steps for a given $w$ coincide modulo $M$. Lifting them directly risks losing the distinction. Instead let $X=\zeta Y$ with $\zeta$ of order $h$ and $Y$ ranging over all $M$th roots. Now $X$ always has order $h$, and the two denominators involve the **same** power of $Y$ but different constants
$$
 A_w=\zeta^{d_w},\qquad B_w=\zeta^{(1-M)d_w}.
$$
They differ since $r\nmid d_w$. Define
$$
 R_w(Z)=\frac{(1+A_wZ)(1+B_wZ)}{(A_w+B_w)Z}.
$$
The two fractions add to $1/R_w(Y^{d_w})$. Consequently
$$
 \sum_{w\in W}\prod_{v\ne w} R_v(Y^{d_v})=0 \qquad(Y^M=1). \tag{3}
$$
If $L=1$ this says $1=0$. Otherwise each $R_v$ is a Laurent trinomial with constant coefficient one.

## 3. Lifting the cancellations

Initially use a separate variable for each $Y^{d_v}$ in (3). Each exponent vector $c$ lies in $\{-1,0,1\}^L$ and has at least one zero. In fact any surviving vector has an **odd** number of zeros. Its coefficient in each summand omitting a zero position is the same product of the nonconstant coefficients at the nonzero positions. These contributions cancel in pairs.

By (3), the coefficients in each class of $c\cdot d\bmod M$ sum to zero, since $Y^M-1$ has $M$ distinct roots. Take the integer matrix $H$ with rows $c-c'$ for all surviving vectors in the same class. We have $Hd=0\bmod M$. Each row has length at most $C=2\sqrt{L-1}$ and even coordinate sum. Thus every nonzero minor of order $j<L$ has magnitude at most $C^j\le C^L/2<M$ by Hadamard's inequality. Every nonzero full-column minor is even and has magnitude at most $C^L<2M$. Since $M$ is odd **none** of the nonzero minors is divisible by $M$.

There is an integer vector $b$ with $Hb=0$ exactly and $b\equiv d\bmod r$. Indeed take the Smith normal form of $H$. The product of the nonzero diagonal entries is the gcd of the maximal-rank minors up to sign, so each has $r$-adic valuation below $a-1$. In the transformed coordinates the congruence modulo $M=r^{a-1}$ forces the corresponding coordinates of $d$ to be zero modulo $r$. Set these coordinates to zero exactly, keep the free ones and undo the unimodular change. For rank zero take $b=d$.

Replacing each $Y^{d_w}$ by $Y^{b_w}$ preserves every cancellation in (3) as a Laurent polynomial identity, with $A_w,B_w$ unchanged. In particular the original sum of paired fractions is identically zero as a rational function with denominators $1+A_w Y^{b_w},1+B_w Y^{b_w}$. The $b_w$ are prime to $r$ and have distinct absolute values.

## 4. A pole that cannot cancel

Choose $w$ with largest $|b_w|=2^j s$, $s$ odd. Take an $h$th root $Y_0$ with $Y_0^{b_w}=A_w^{-1}$, possible since $r\nmid b_w$. For a primitive $s$th root $\theta$, the point $Y_0\theta$ is a pole of order $2^j$ of the first fraction at $w$. This follows by extracting the power of two in the exponent, leaving a binomial of odd degree with simple nonzero roots. Negative exponents give the same local multiplicity. The other fraction at $w$ is regular since $A_w\ne B_w$.

For any other denominator to vanish there, $\theta^{b_v}$ must be an $h$th root of unity, hence one since $r\nmid s$. Thus $s\mid b_v$. As $|b_v|<2^j s$, its pole has strictly smaller order. The pole at $w$ cannot cancel. This proves (2).

## 5. The finite part

For $t\le3$ the deterministic criterion leaves the following cases. The [standard-library Python script](audit_faithful_lift.py) checks every one by finding an actual residue with $D\beta=1$. It uses the odd prime divisors of $r-1$ and constructs shifts of their exact orders by modular powering.

| $t$ | $L$ | Largest $M$ requiring a check | Pairs $(r,a)$ checked |
|---:|---:|---:|---:|
| 0 | 1 | none | 0 |
| 1 | 2 | 2 | 0 |
| 2 | 4 | 72 | 5 |
| 3 | 8 | 307328 | 9567 |

The enumeration is exhaustive since $r\le M$. All 9572 checks found $x=1+rj$ with $0\le j\le13$. This bound on $j$ is an observation about those checks only. Run `python3 -B audit_faithful_lift.py` with assertions enabled.

## 6. Application to the Lucas sequence

Use the [two conjugations and the extra tests](prescribed-support.md#3-realizing-the-tests) on the **full** unit group. Explicitly include $i,\sqrt2$, the square roots of the primes in $S$, an $h$th root of unity $\xi=\exp(2\pi i/h)$ and the square roots of all $E_j=(\xi^j-\xi^{-j})/(\xi-\xi^{-1})$ for unit residues $j$ in the Galois extension there. Include $\sqrt Q$ when $Q$ is fixed. The sign of the image of $E_j$ under $\xi\mapsto\xi^v$ is $(-1)^{\beta(vj)+\beta(v)}$. Thus the same product of conjugations realizes the bit
$$
 \eta_v(j)=\beta(vj)+\beta(v)+\beta(j)+\beta(1)
$$
for every unit $v$, without any choice of square representative. All probes are $1\bmod8$ and make members of $S$ squares. At each probe prescribe the reduced roots as in that argument.

For any $n\ge3$ supported on (1), apply §1 to $F=\prod_{p\mid n}(1+T_{p^{-1}})\beta$ over the distinct primes of $n$. Then $DF\ne0$, so $F$ is nonconstant. The character bit of the homogeneous cyclotomic factor $C_n$ at the probe for $v$ equals $F(vn)+F(n)$ by Möbius inversion. This detects a nonsquare since $n$ is a unit and $v$ is arbitrary.

Use $B$ extra probes of identity Frobenius, where the bit is zero. Among primes satisfying (1), keep $S$ and require every other prime to be a nonsquare at some extra probe. Exclude the probes themselves. Without a witness, $C_n$ up to sign and squares is a product of a power of two and possibly the largest odd index prime by [the order argument](odd-orbit.md#1-the-only-possible-extra-odd-factor). The latter, if outside $S$ and present to odd order, contradicts an extra probe. Otherwise every probe gives bit zero, also impossible.

There are $2^u$ forbidden unit classes at $h$ by cyclicity. The stated density and density-one coefficient conclusion now follow from [the same progression count and disjoint Chebotarev lists](prescribed-support.md#4-returning-primes-and-density). All indices in this set are covered simultaneously. It still omits a positive proportion of primes and does not give Granville's eventual conclusion for a fixed arbitrary sequence.

This proof uses paper arguments and a finite computation in §5. There is no end-to-end Lean verification or priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
