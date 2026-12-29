# A gap at each proper level of a returning prime

**New proof draft, awaiting independent audit.** Assume the setting and arithmetic inputs of [the quadrant test](return-quarters.md), with $N$ odd and $Q\equiv2\bmod4$. In particular $N=hq^e$, $h>1$, $q$ the largest prime, $e\ge2$ and $q$ occurs to odd valuation in $C_n$. Put $a=\operatorname{rad}(h)$. Suppose a witness is missing. For **every** divisor
$$
 v\mid N/(a q^2),\qquad v>1,
$$
put $y=\|v\rho\|$, distance to the nearest integer. Here $\rho=\theta/\pi$ for $n=N$ and $1/2-\theta/\pi$ for $n=2N$. Let
$$
 b=(q-1)/2,\qquad g=\lfloor qy\rfloor,\qquad l=\lfloor qy+1/2\rfloor,\qquad t=b-l.
$$
Then $g,t>0$ and
$$
 a g(g+1)/2\ \ge q,\qquad
 a t(t+1)\ \ge q. \tag{1}
$$
Also put $u=|\lfloor2qy\rfloor-b|$. Then $2a u^2\ge q$ unless $u=0$, and that exception requires $q\equiv1\pmod8$ and $q\le8a^2$. The [subsequent rotation proof](central.md) excludes this last exception as well. No dimension assumption on the signs is needed.

![Three necessary gaps for a folded angle at q equal to 193.](separated.svg)

Thus the quadrant alone loses information. There are gaps on approaching either end of the folded interval. There are no proper levels of this kind when $e=2$ and $h$ is squarefree.

## Keep one table at both levels

Use the notation $H,\lambda,A$ of the quadrant test. On functions on $\mathbb F_q^\times$ write
$$
 T_i f(x)=f(ix),\quad I(x)=H(1/x),\quad D=\sum_{w\mid a}T_{1/w},\quad
 S_j=\sum_{i=1}^j T_i,\quad O_j=\sum_{i=1}^j T_{i-b-1}.
$$
In these sums omit any index zero modulo $q$. Work over $\mathbb F_2$ modulo **constant functions only**. At each level $m=N/v$, including $v=1$, use $u=\{v\rho\}$, $G=\lfloor qu\rfloor$, $J=\lfloor qu+1/2\rfloor$. Here $G,J$ are not yet folded. The exact equations are
$$
 S_G A=\lambda+[v=1]DI,\qquad
 O_J(A+D H)=[v=1]D(1+T_2)I. \tag{2}
$$

These are the [two projected equations](support.md#1-the-two-equations-for-arbitrary-support) with the lower levels retained. To verify them, keep all nonconstant terms of the [crossing count](return-quarters.md#3-two-lists-of-crossings-at-every-level). Each complete cycle of crossing indices contributes a constant. The midpoint correction at residue $z$ counts positions through $(aq-1)/2$ prime to $a$, at residue $z\bmod q$. Removing multiples of each $w\mid a$ leaves complete blocks of $q$ then the first $b$ residues, evaluated at $z/w$. This gives $D H$ up to a constant, identical at every level. The reference at $v=1$ contributes $D I$ for the first slope, since $H(-wt)=H(w/x)$ for slope parameter $t=-1/x$. At the doubled slope the upper-half bit of the modular half is the parity of the first inverse, giving $1+H(w/(2x))$ when $q\nmid w$. This supplies the second right side after addition. Proper levels have zero reference and all old bits are constant in $x$. Crucially, $A$ counts the same original positions through the original cutoff $k$ at every level.

For $v>1$ the two numbers of summands have parities $b$ and zero by the quadrant test. Compare (2) at $v$ and 1 by applying the two $S$ operators in opposite orders and adding. They commute, and applying any sum of translates to $\lambda$ multiplies it by its length modulo constants. The two lengths have the same parity. Doing the same with the $O$ operators gives
$$
 S_G DI=0,\qquad O_J D(1+T_2)I=0. \tag{3}
$$

We may fold $u$ to $y$. Under $u\mapsto1-u$ the lengths become $q-1-G$ and $q-J$. The corresponding operators, acting modulo constants, are the old operators followed by $T_{-1}$, by complementing the full residue list. The right sides at a proper level in (2) are unchanged modulo constants. Thus (2) at the proper level and (3) hold for $g,l$.

We cannot have $g=0$ since $\lambda$ is nonconstant. We cannot have $l=b$ or $b+1$, since $O_b=O_{b+1}$ sums over the upper half, so $O_b A=\lambda$ by the lower law and $O_b D H=0$ modulo constants by evenness of $DH$. This contradicts (2). In particular $t=b-l>0$.

We also have $O_b D(1+T_2)I=0$ modulo constants. Indeed $O_b I(x)=\sum_u H(u)H(1/(ux))$. Pair $u$ with $1/(ux)$. Off-diagonal terms cancel. If $1/x$ is a square the two fixed points are opposite, one in the upper half. Thus $O_b I=1+\lambda$, whose difference under doubling is constant. Subtract the second equation in (3) from this identity. The last $t$ terms of $O_b$ have indices $-t,\ldots,-1$. Therefore
$$
 S_g DI=0,\qquad S_t D(1+T_2)I=0\pmod{\text{constants}}. \tag{4}
$$

## The degree obstruction

Invert the argument in the first sum of (4). It says
$$
 \sum_{1\le i\le g,\ w\mid a} H(w x/i)
$$
is constant on $\mathbb F_q^\times$. A small but necessary point is that this constant might be one. Set $H(0)=0$ and take the additive Fourier sum at each nonidentity $q$th root $z$ over $\overline{\mathbb F}_2$. The transform of the constant on the nonzero residues is the same constant, since $\sum_{j=1}^{q-1}z^j=1$. We have
$$
 \sum_{j=b+1}^{q-1} z^{2j}=\frac{1}{1+z},
$$
by summing the odd powers and using $z^q=1$. Using frequency $z^{2a}$ and relabeling $a/w$ by $w$, we conclude that
$$
 R(X)=\sum_{1\le i\le g,\ w\mid a}\frac{1}{1+X^{iw}}
$$
takes a fixed bit at all $q-1$ such roots. The second equation of (4), using frequency $z^{4a}$, gives the same conclusion with a possibly different bit for
$$
 R'(X)=\sum_{1\le i\le t,\ w\mid a}
 \left(\frac{1}{1+X^{iw}}+\frac{1}{1+X^{2iw}}\right).
$$
Neither function is constant as a rational function. Only $i=w=1$ in the undoubled sum contributes the coefficient of $X$ at zero. After subtracting the target bit, clear $1+X^{ia}$ once for each $i$ in the first case and its square in the second, since $w\mid a$. Each resulting polynomial vanishes at the $q-1$ roots. It vanishes at $X=1$ as well, since each summand leaves an unused factor if the list has more than one index. For a single index in the first case each quotient $(1+X^a)/(1+X^w)$ has value one there since $a/w$ is odd, and their number is even. In the second case the squared-denominator terms cancel there by the same parity and the others vanish. The respective degree bounds are the left sides of (1), proving the result.

## A third gap at a quarter turn

Let $F=D(1+T_2)I$, $c=l-g$ and $m=2g+c=\lfloor2qy\rfloor$. By (3) and (4), $S_g F$ and $O_l F$ are constant. The odd terms of $S_m$ give $T_2O_l$ and the even terms give $T_2 S_g$. Thus $S_m F$ is constant. So is $S_b F$, since $F$ is even. Their difference is a consecutive sum whose indices, after doubling and allowing signs, are $1,3,\ldots,2u-1$ for $u=|m-b|$. For $u>0$ the preceding doubled rational-function argument now gives $2a u^2\ge q$, using the sum of the first $u$ odd numbers.

**What if $u=0$?** Then $g=\lfloor q/4\rfloor$. We give an exclusion even though the preceding difference is empty. We use $q\equiv\pm1\pmod8$ and $8a\mid q-(-1)^b$ here. These follow from [the residue argument](two-routes.md#1-which-primes-can-return), whose first part requires only two distinct odd primes, odd valuation of $q$ and $n/\operatorname{rad}(n)\ge3$ as explained [here](mixed_rigidity.md#1-a-mask-with-two-intervals). In particular $2a<q-1$.

On $L=\mathbb F_q^\times/\{\pm1\}$ put $J(x)=H(x)+H(2x)$ and $W(x)=\sum_{w\mid a}J(wx)$. Then $F(y)=W(1/(2y))$. Taking the representatives $1,\ldots,b$, the selector for $S_g$ is $1+J$. Consequently $S_g F$ constant says that the multiplicative convolution $J*W$ is constant, where $(f*g)(z)=\sum_{i\in L}f(i)g(z/i)$. Summing translations by the divisors of $a$ shows that $W*W=0$, since their number is even.

Pairing $i$ with $z/i$ gives
$$
 (W*W)(z)=\sum_{i^2=z} W(i).
$$
If $q\equiv7\pmod8$, squaring is bijective on $L$, so $W=0$. This is impossible since the additive transform of $W$ at $z^{4a}$ for nonidentity $q$th roots is
$$
 M(z)=\sum_{w\mid a}\left(\frac1{1+z^w}+\frac1{1+z^{2w}}\right),
$$
nonzero at some such root by the degree bound $2a$ and the nonzero coefficient at $X$.

If $q\equiv1\pmod8$, the equality forces $W(rx)=W(x)$ for $r^2=-1\bmod q$. By the two-squares theorem for primes write $q=d^2+f^2$ with positive distinct $d,f$. Take $r=f/d\bmod q$. The transform is invariant under the same permutation, so $M(z^d)=M(z^f)$ at all these roots. The rational functions differ because their first nonconstant powers have different degrees. Clear the two denominators $1+X^{2ad}$ and $1+X^{2af}$. The resulting polynomial also vanishes at 1 and has degree at most $2a(d+f)\le2a\sqrt{2q}$. This excludes $u=0$ when $q>8a^2$, in particular whenever $a^2\mid h$ in this branch since $8h\mid q-1$. We do not rule out the central digit by this proof for smaller $q\equiv1\pmod8$.

[Diagonal.lean](Diagonal.lean) checks the involution identity for a general finite commutative group and the square and nonsquare calculations for the half projection. [Rebuild instructions](checkpoint-returns.md). [TwoLevels.lean](TwoLevels.lean) verifies the elimination of a common table from two sums of translates with matching length parity, including the character and both additive constants. The links to arithmetic and the Fourier arguments remain on paper. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the research and exposition. No priority claim is made.

## A false strengthening

One might hope that $S_g DI$ cannot be constant for *any* $1\le g<b$ with $g\equiv b\bmod 2$, for every odd squarefree $1<a<q$. This is false. Take $q=29$, $a=17$ and $g=6$. Then $S_6 DI$ is identically zero. The second test at $l=6$ is nonconstant, taking values 0 at $x=1$ and 1 at $x=4$. This is an abstract counterexample to discarding one of the tests, not a Lucas counterexample. The arithmetic requires $q\equiv\pm1\bmod8$ and $2a\mid q-(-1)^{(q-1)/2}$, both false in this example. A diagnostic scan in [testlevels.py](testlevels.py) checked 85 eligible $(q,a)$ at $7\le q<620$ with no interior $g$ surviving even the first test. In 618 pairs at $7\le q<120$ without either arithmetic constraint, this was the only interior survivor of the first test. In all 703 trials the program also checks the convolution square in three ways, directly, by its diagonal and through the quarter interval. These counts are finite evidence only. The [crossing audit](audit_return.py) checks the two exact top reference tables up to constants in its odd top-level samples.
