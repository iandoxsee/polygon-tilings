# Splitting a long period into two shorter ones

**Proof draft for independent review.** Use the [return hypotheses and projection](period-switch.md). Thus $U_{j+2}=PU_{j+1}-QU_j$, $U_0=0,U_1=1$, with nonzero coprime integer coefficients, $P^2<4Q$, and nontorsion root ratio. An odd prime $q$ outside $Q(P^2-4Q)$ first divides at $H=2^c h$ with $h$ odd, $h\ge5$. Put $a=\operatorname{rad}(h)$ and let $\delta$ be the codimension of the binary sine signatures at $q$.

**Claim.** If some $Hq^b$, $b\ge1$, lacks a first prime divisor of odd valuation outside the discriminant, then

$$ \delta+1\gg(\log q)^{1/7}. $$

In particular **for any fixed bound on missing signatures, every sufficiently large returning prime works, with no bound on the size or number of factors of $H$**. The result is uniform in the coefficients and exponent. The earlier [short-period proof](period-switch.md) alone required room depending on $q/a$ for positive deficiency. We have no upper bound on $\delta$ that makes this sufficient at every prime.

The key finite estimate is the following. If $a=pw$ is composite with $p$ prime then failure requires

$$ p\le 2500(3\delta+2)^7. $$

For instance when $\delta=3$ this gives $p\le 2500\cdot11^7=48,717,927,500$. The constants are intentionally loose. The gain is in the quantifiers. If $a$ is large it must contain a large prime. Removing that prime leaves two terms, one sampled $p$ times as fast as the other. A short relation among **odd multipliers** lets us separate their contributions. The relation itself can have even or odd length.

![The two short periods cannot both hide the same error after a shift.](split-period.svg)

## 1. A relation with odd multipliers

Suppose failure. The [arithmetic step](period-switch.md#1-the-extra-room) gives $q=sa+\epsilon$, $4\mid s$, $\epsilon=\pm1$. Write $u_d(z)=[(z,d)=1]$ on integers. For real $x$, integer $z$, and nonnegative radii $R,L$, define the binary sum

$$ F_d(x,z;R,L)=
 \sum_{v\in\mathbb Z} u_d(z+\epsilon v)
 \big([|x+v|<R]+[|x+v|<L]\big). $$

Let $B_d(y;R,L)=F_d(y/q,y;R,L)$ for integers $y$. This is periodic modulo $q$ for $d\mid a$ by reindexing. At the first layer of the [projection](period-switch.md#2-the-projected-word), take $R=(k+1/2)/q$ for its moving cutoff $k$ and $L=0,h/6$ or $h/3$ for its reference. Thus $Y(y)=B_a(y;R,L)$ on nonzero residues. Use $Y(0)=0$, also the value given by pairing. Changes exactly at a reference endpoint do not affect units.

$Y$ is nonzero and $Y+\mathbf1$ lies in a translation-invariant space of dimension $\delta$ on the multiplicative group modulo sign. Hence the dimension of the translates of $Y$ is at most $\delta+1$. A basis must cover all nonzero positions, so $Y$ has weight at least $(q-1)/(\delta+1)$ on all nonzero residues. Put $N=3\delta+2$. A dependence among the $\delta+1$ translates of $Y+\mathbf1$ by the first $\delta+1$ odd integers not divisible by $w$, all at most $N$, gives

$$ \sum_{i\in I}Y(iy)=c_0\qquad (q\nmid y), \tag{1} $$

for some nonempty set $I$ of these integers and a constant $c_0$. We now assume $p>2500N^7$, so all multipliers are units at $p$ and $q$.

The elementary identity $u_a(j)=u_w(j)+[p\mid j]u_w(j/p)$ in binary arithmetic yields

$$ Y(px)=B_w(px;R,L)+B_w(x;R/p,L/p). \tag{2} $$

Indeed in the second sum the integer $px+vq$ is divisible by $p$ exactly when $p\mid v$. Both reference radii are multiples of $1/6$ since $p\mid h$.

## 2. Removing a prime on any sufficiently long piece

For radii $R,L$ consider

$$ E_d(x,z)=\sum_{i\in I}F_d(ix,iz;R,L). $$

Formal breaks are all $x$ with $ix\equiv\pm R,\pm L\bmod1$ or $ix\equiv0\bmod1$ for some $i$. We include the extra zeroes to avoid the exceptional input in (1). On a component of their complement all lists of $v$ are fixed. Put $e=6N^2w/q$. We claim

$$ E_w(x,z)=0\quad\text{for every integer }z\text{ if }x
 \text{ has distance greater than } e\text{ from all breaks}. \tag{3} $$

In the component containing $x$, (1) says that the expression for $E_a(x,y)$ is constant on the consecutive integers $y$ with $y/q$ in that component. Take its difference at $y+1,y$. In each list the shift by $i$ of $iy+\epsilon v$ cancels all but at most $2i$ terms at the ends, by moving $v$ by $\epsilon i$. Over both lists and all slopes this leaves at most $4\sum i\le4N^2$ terms.

For any fixed residue $z\bmod w$ there are at least $4N^2+1$ eligible consecutive lifts $y=z+jw$ with both points in the piece, since the piece has length greater than $2eq$ in integer steps. For each term at most one class of $j\bmod p$ hits a multiple of $p$ since $iw$ is invertible there. Choose a lift avoiding them all. The difference with $u_a$ replaced by $u_w$ therefore vanishes at $z$. Since $z$ was arbitrary, $E_w(x,z)$ is constant in $z$. Its sum over the odd period $w$ is zero. Indeed even for $i$ sharing primes with $w$, a term counts zero or $g\varphi(w/g)$ with $g=(i,w)$.

## 3. Localizing the word from (3)

For **any** nonnegative radii with $6L$ integral, we show that (3) forces
$$ F_w(x,z;R,L)=0\quad\text{if}\quad \operatorname{dist}(x,\tfrac16\mathbb Z)>\eta,
 \qquad \eta=32N^3 e. \tag{4} $$

Set $f(x)=F_w(x,0;R,L)$. Then $F_w(x,z;R,L)=f(x-\epsilon z)$ by shifting the summation index. The function $f$ is even, periodic modulo $w$, and off the formal breaks is a step function. If it is constant there, it is zero there because summing over $w$ consecutive integer translates gives zero. We ignore values exactly at the formal breaks in this paragraph.

Let $d$ be the distance of $R$ from the sixths. If $d>\eta$, distinct possible jumps of $f$ are separated by at least $d$, because they lie in $\mathbb Z\pm R$ or $\mathbb Z\pm L$. Suppose $f$ has a genuine jump. Its first positive jump $b$ is at least $d$. The sum $\sum_{i\in I} f(ix)$ changes at $b/\max I$, with no other genuine jump within $d/N^2$ on either side. Indeed the other first jumps are at least $b/N^2$ farther to the right. One of the adjacent open intervals of length $d/(2N^2)$ therefore has value one throughout off the formal breaks. In this interval there are at most five formal breaks per slope even after extending each end by $e$, since the extended length is less than $1/N$. Their $e$-neighborhoods have total length at most $10Ne<d/(2N^2)$. This contradicts (3) at $z=0$. Thus $f$ vanishes off the breaks. It also vanishes at the moving endpoints away from the sixths, since an isolated endpoint value there agrees with one of its one-sided limits.

If $d\le\eta$, round $R$ to the nearest sixth. In the rounded sum all formal breaks are multiples of $1/(6i)$ for some $i\in I$, so distinct ones are at least $1/(6N^2)$ apart. Since $2(e+\eta)<1/(6N^2)$ by $p>2500N^7$ and $q\ge4pw-1$, each intervening open segment contains a point farther than $e+\eta$ from all rounded breaks. At this point the original and rounded sums agree and vanish by (3). The rounded sum thus vanishes everywhere off its breaks. The same first-jump argument gives a constant rounded $f$, necessarily zero off the breaks. Undoing the rounding proves (4).

## 4. Moving by one short period

Write $E'_w$ for $E_w$ with radii $R/p,L/p$. By (1) and (2), at integers $x$ prime to $q$,

$$ E_w(px/q,px)+E'_w(x/q,x)=c_0. $$

Take a piece for the second term of length greater than $2e$ on the real scale. For every residue $z\bmod w$ choose $x\equiv z\bmod w$ with both $x/q$ and $(x+w)/q$ inside this piece. Neither is integral. The second term agrees at these two inputs, so the first agrees too.

It cannot be one at both. By (4) a one requires the argument $px/q$ to be within $\eta$ of a multiple of $1/(6i)$ for some $i\in I$. Two ones would put $pw/q$ within $2\eta$ of a multiple of $1/(6ij)$ with $i,j\in I$. But $4\mid s$ and $i,j$ are odd, so $s\nmid6ij$. Consequently

$$ \operatorname{dist}(pw/q,\tfrac{1}{6ij}\mathbb Z)
 \ge \frac1{6N^2s}-\frac1{sq}>2\eta, $$

using $q=spw+\epsilon$ and $p>2500N^7$. This is where the factor of four coming from the arithmetic makes the two periods incompatible.

Hence on every such piece $E'_w$ is $c_0$ for all residues. Its sum over one period is even by §2, so the value is zero. Thus (3) holds with the second pair of radii as well. Applying (4) again localizes **both** terms of (2).

For each term at most $12\eta q+6$ residues on the grid can lie within $\eta$ of the sixths, since multiplication by $p$ permutes the grid. Hence

$$ (q-1)/(\delta+1)\le |\operatorname{supp}Y|\le24\eta q+12. $$

The right side is at most $4608N^5w+12$, strictly smaller than $(q-1)/N$ since $q\ge4pw-1$. This proves the finite estimate.

## 5. From the largest prime to the whole cofactor

For composite $a$, apply the bound to its largest prime factor. Since $a$ is squarefree, Chebyshev's estimate $\sum_{\ell\le X,\ \ell\ {\rm prime}}\log\ell=O(X)$ gives $\log a\ll(\delta+1)^7$. Failure also implies $q\ll a(\delta+1)^3$ by the [previous period bound](period-switch.md), so $\log q\ll(\delta+1)^7$.

If $a$ is prime, each prefix equals the sum of the unfiltered prefix and the deleted multiples of $a$. On reduction modulo $q$ each is a constant plus one cyclic interval, since every complete block of $q$ consecutive integers contributes once to each residue. For the deleted multiples use step $a$. Thus $Y$ is a constant plus at most four cyclic intervals in possibly different directions. It is nonconstant off zero by [the parity argument](period-switch.md#3-one-complete-period), which excludes both constants independently of rank. The [interval rank bound](rank-cover.md) gives $\delta+1\gg\sqrt q$ in this case.

The [finite audit](audit_split_period.py) tests the split equation, first differences on lifts and numerical inequalities. The theorem is a paper argument subject to the linked arithmetic and rank arguments. A universal estimate for the signature defect, or a way to avoid the need for one, remains open. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
