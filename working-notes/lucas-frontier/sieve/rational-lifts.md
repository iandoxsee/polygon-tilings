# Excluding every fixed rational near the half endpoint

**Proof draft.** Use the [odd descent hypotheses and notation](odd-descent.md) with $m=pq$, $5\le p<q$. The roots are complex, $Q\equiv2\bmod4$, the coefficients are coprime, $n$ is outside $m,2m,4m$, a witness is absent and the old valuation at $q$ is odd. In particular
$$
 X=m-2K-2,\quad Y=p-2\lfloor K/q\rfloor-2,\quad
 Z=p-2D-2,\quad D=\min(K\bmod p,p-1-(K\bmod p)).
$$

Fix $\varepsilon,\eta>0$ and **any** reduced fraction $\beta=r/d$ in $(0,1)$. For all sufficiently large $m$ depending on these parameters a failure cannot have
$$
                  X\le m^{1-\varepsilon},\qquad |Z/p-\beta|\le m^{-\eta}.
$$
Previously we had an exclusion at $1/2$ and a restriction to neighborhoods of fractions with odd numerator. For every fixed $0<\delta<\varepsilon/4$, the fractions supplied by [odd descent](odd-descent.md) must now have denominators tending to infinity. This leaves unbounded denominators, even those growing more slowly than every fixed power of $m$. There is no claim to exclude them here.

**Idea.** Opposite parity of a numerator and denominator makes the upper overlap zero, so the lower counts in the two directions agree. Odd pairs give the nonzero count we want to test. We synthesize their lower counts by summing opposite-parity counts over lifts to larger powers of two. The only errors come from positions landing exactly on a rational boundary. These errors vary at a smaller scale than the upper count.

![Dyadic lifting from a sixth to a third and a complementary two thirds](rational-lifts.svg)

## 1. A test family

Pass to an unbounded sequence of putative failures satisfying the displayed bounds. Decrease the exponents if necessary so both are below $1/4$. As in [odd descent](odd-descent.md#1-the-finite-implication),
$$
 X\ge q>\sqrt m,\qquad p\ge m^\varepsilon,\qquad 1\le Y\le X/q.
$$
Take $N=\lfloor m^{\min(\varepsilon,\eta)/4}\rfloor$ and odd $t\in[N,2N]$. Later we restrict to an arithmetic progression. Put $s=t+2$. All positive entries used below are $O_\beta(N)$, so they are units modulo $m$ and their products with $X$ are $o(m)$.

Write $B_b(a)$ for the parity of the mixed count from the odd list through $Y$ into the odd list through $Z$, with multiplier $a/b$. For each odd $1\le y\le Y$ its test is
$$
     |k+ay/p|_{2b}\le bZ/p,\qquad k\equiv(b-ay)p^{-1}\bmod 2b ,
$$
where bars denote distance to a multiple. Use [the mixed comparison](odd-triangle.md#1-the-exact-test) on the complemented prefixes. For distinct positive $a,b$ here we have $a\not\equiv\pm b\bmod p$. Consequently
$$
 B_b(a)=B_a(b)\quad(a,b\text{ of opposite parity}),\qquad
 B_t(s)+B_s(t)=\#\{1\le j\le X/s:(j,2m)=1\}\pmod2.       \tag{1}
$$
Indeed upstairs a hit requires ordinary equality between the two products. Opposite parity precludes it, while $s,t$ are coprime odd.

Replace each test by the strict test $|k|_{2b}<b\beta$ and denote the resulting parity by $F_b(a)$. This is exact except at equality since $O_\beta(N)(Y/p+m^{-\eta})=o(1/d)$. For odd $a,b$ the integer $k$ is even. We first treat $r$ odd, so equality is impossible at these odd pairs. We will also require $t,s$ to avoid multiples of the odd part $d_0$ of $d$ if $d_0>1$. This is possible by choosing $t\equiv-1\bmod 2d_0$.

## 2. Turn odd pairs into opposite pairs

Fix $(b,v)=(t,s)$ or $(s,t)$. For each $y$ take $k_0\equiv(b-vy)p^{-1}\bmod 2b$ and $z=k_0/b$. Write $G_c(z)=[|z|_2<c]$, $0<c<1$. The desired test is $G_\beta(z)$.

For $L=2^i$ and $\lambda$ any nonnegative power of two, take the $L$ arguments
$$
 a_j=\begin{cases}
          2\lambda & L=1,\\
          (2j+1)b+\lambda(v-b) & L>1,\quad 0\le j<L.
      \end{cases}
$$
These have parity opposite to $Lb$. For $L=1$ the sign of $v-b=\pm2$ is immaterial to the strict distance test. For $L>1$ the residues $(Lb-a_jy)/p\bmod 2Lb$, using modular division, are exactly the $L$ lifts of $b+\lambda k_0\bmod 2b$. Indeed they agree there, and the step $-2by/p$ cycles through the lifts since $y$ is odd.

Put $c=|L\beta|_2$ and only use lifts with $0<c<1$. Summing the strict tests at denominator $Lb$ now gives, modulo two, the bit
$$
                       1+G_{1-c}(\lambda z).                    \tag{2}
$$
To see this, count integers in the progression $1+\lambda z+2\mathbb Z$ inside $(-L\beta,L\beta)$. Its length is less than $2L$. Increasing the radius by two changes the count by two, and replacing a radius $x\in(0,2)$ by $2-x$ preserves parity away from the boundary. This gives $[|1+\lambda z|_2<c]$. No tie occurs for the lifts used here. If $d_0>1$ this follows from $d_0\nmid b$, and if $d_0=1$ we stop before $d\mid L$.

Here is how to synthesize $G_\beta(z)$. For $0<c<1$, $c\ne1/2$, away from boundaries,
$$
 G_c(x)=1+G_{1-c}(x)+G_{|2c|_2}(2x)\pmod2.         \tag{3}
$$
Indeed the difference of the first two prefixes is the middle strip between $c$ and $1-c$ in absolute distance. Apply this successively with $c=|2^i\beta|_2$ and $x=2^i z$, using (2) for the complementary term. No tie arises, since $d_0\nmid b$ when $d_0>1$, while for $d$ a power of two all the fractions used have even denominator and $b$ is odd. At $c=1/2$, (2) already gives the desired bit up to a constant.

If $d=2^h d_0$ with $d_0>1$ odd, stop after $h$ doublings. Then $c=|2^h\beta|_2$ has odd numerator over $d_0$. Choose $j>0$ with $2^j\equiv1\bmod d_0$. Thus $|2^{h+j}\beta|_2=1-c$ by parity. Formula (2) with $L=2^{h+j},\lambda=2^h$ gives the final bit up to a constant. This works also for $h=0$.

For **even** $r$ the denominator is odd. Choose $j>0$ with $2^j\equiv1\bmod d$. Then $|2^j\beta|_2=\beta$, which would not supply its complement. Instead use [odd descent](odd-descent.md) with $\delta<\min(\varepsilon/4,\eta/2)$. Its approximating fraction with odd numerator and denominator at most $m^\delta$ is distinct from $\beta$ and at distance at least $1/(d m^\delta)$ from it. This contradicts the two approximation bounds. Thus only odd $r$ needs the lifting argument.

## 3. Track boundary errors instead of discarding them

We now have a fixed finite sum of $F_b(a)$ for opposite-parity arguments, plus constants independent of $t$. For each, swap $(a,b)$ as needed using (1), including both correction terms $B_b(a)+F_b(a)$ and $B_a(b)+F_a(b)$. Fold $a>b$ to $|a-2b|$ at no cost for $F$, by reduction modulo $2b$ and reflection. At $a=0$ the strict count vanishes.

The number of operations is bounded in terms of $\beta$. Indeed initially both arguments are affine in $t$ with nonnegative integer slopes of opposite parity. The determinant of the two rows (slope, constant term) is nonzero and stays nonzero up to sign. While both slopes are positive they are distinct. After ordering, each fold strictly decreases their sum and preserves opposite parity. Once one entry is constant, put it in the denominator by a final swap if necessary. The strict count then depends only on the other entry modulo twice that constant, for fixed $p,Y$. Restrict $t$ to a fixed progression to keep all terminal residues constant. In particular, we never take a growing number of small subtractions.

The correction at $(a,b)$ is zero unless $d\mid b$. Otherwise an equality has $k\equiv \sigma rb/d\bmod 2b$ for $\sigma=\pm1$. We then have
$$
                     y=bn/d,\qquad an\equiv d-\sigma rp\bmod 2d
$$
for a positive integer $n$. The substitution needs care if $a,b$ are not coprime. In the applications they **are coprime**: $v-b=\pm2$, $b$ in §2 is odd and $L,\lambda$ are powers of two. For $L>1$, $a_j$ is odd and coprime to $b$; for $L=1$, $b$ is coprime to $2\lambda$. Swaps and folds preserve the gcd. Thus $b\mid dy$ follows by multiplying the defining congruence by $d$, which justifies the substitution in both directions.

Require $(b/d)n$ odd and $n\le dY/b$. The actual test includes this boundary point precisely if
$$
                       \sigma a n\le dZ-rp .
$$
This follows by substituting $y=bn/d$ into the original inequality. The perturbations are too small to reach zero or cross the midpoint since $0<\beta<1$. Fix $p\bmod 2d$ on a subsequence and restrict $t$ further modulo $2d$. The allowed classes for $n$ modulo $2d$ are then fixed. Thus each correction counts these classes up to $dY/b$, cut by a second upper or lower bound with endpoint $|dZ-rp|/a$. All denominators are positive affine functions of $t$ or fixed constants.

## 4. The largest reciprocal phase cannot cancel

The top count on the right in (1) is the number of positive odd integers through $X/(t+2)$ after deleting multiples of $p,q$. By inclusion-exclusion the deletion counts use numerators $X/p,X/q$. There is no multiple of $m$. The count before deletion has parity a nonconstant periodic step function of $X/(t+2)$ of period four.

In contrast, every remaining term uses a bounded number of counts in residue classes with endpoints
$$
                   U/(At+B),\qquad U=o(X)
$$
or endpoints independent of $t$. Indeed $Y\le X/q$ and $|dZ-rp|\le dp\,m^{-\eta}=o(X)$ as $X\ge q>p$. A comparison of two endpoints changes at most once. Restrict $t/N$ to a fixed open subinterval of $(1,2)$ avoiding the limits of all such change points after passing to subsequences. Thus every count can be split into differences of individual cumulative counts, allowing strict and weak inequalities. Terms with $A=0$ are constant for fixed $m$. For $A>0$ take limits of $U/N$ on subsequences. Bounded limits give step functions which are constant on a further subinterval away from jumps. For a zero limit, pass to a subsequence fixing whether $U=0$ or $U>0$, so the appropriate one-sided value is fixed. All remaining endpoints vary on scales tending to infinity, with parities periodic of period $4d$.

As in [the reciprocal proof](power-gap.md#reciprocal-phases), pass to a weak limit on circles of common length $4d$. The leading coordinate is uniform and independent of all others. Indeed in any fixed Fourier combination with nonzero leading coefficient, divide the phase by $X/N\to\infty$ and use $z=t/N$. The result tends with every derivative to a nonzero multiple of $1/z$, since each other numerator is $o(X)$ and all slopes are fixed. The same holds for any single other growing coordinate on its own scale. For clarity, each such scale $H$ is bounded by a fixed power of $N$. Choose an integer $l$ larger than that power and a shift asymptotic to $NH^{-1/l}$ divisible by the fixed progression modulus. As in [the shifted version](directed-gap.md#3-above-the-square-root-scale), after $l$ differencing steps with fixed positive multiples of this shift the phases converge uniformly to the $l$th derivative times the product of those multiples. The normalized integrals tend to zero as the product grows by changing variable in this nonconstant reciprocal power. Averaging the shifts and applying van der Corput gives zero limiting Fourier coefficient. This proves the asserted independence and uniform marginals.

The jumps of all step functions therefore have limiting measure zero. Both values of the leading parity have positive limiting probability even after adding all other terms, contradicting (1).

This argument uses fixed $d$ twice, for the number of dyadic lifts and the finite list of reciprocal phases. The [integer audit](audit_rational_lifts.py) tests lifting, folding and the exact boundary corrections separately. There is no claim of priority or complete formal verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and verification.

[Lean](FoldedLifts.lean) verifies the single doubling identity off the boundaries and the scaled boundary inequality. See the [runner](verify_folded_lifts.sh) and [axiom report](folded-lifts-lean.txt) for this batch.
