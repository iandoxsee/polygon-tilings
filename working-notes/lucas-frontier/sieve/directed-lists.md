# Directed counts on three odd lists

**Proof draft for independent review.** Use the [returning-prime hypotheses](lower-overlap.md) with $m=Mq$, $M\ge5$, $q$ the largest prime, $E=1$. Thus the roots are complex, the coefficients are coprime, $Q\equiv2\bmod4$, the index is outside $m,2m,4m$, a witness is missing, and the old prime $q$ has odd valuation in the cyclotomic factor. In particular $q\equiv e\bmod M$, $e=\pm1$. Write
$$
 D=\min(K\bmod M,M-1-(K\bmod M)),\quad J=\lfloor K/q\rfloor,
 \qquad X=m-2K-2,\quad Y=M-2J-2,\quad Z=M-2D-2.
$$

**Quantitative gain.** Suppose $M=p$ is prime. Fix $\varepsilon>0$. If $X\le m^{1-\varepsilon}$, then for all sufficiently large $m$ depending on $\varepsilon$,
$$
  \min(Z/p,1-Z/p)>\exp\left(-\frac{10\log p}{\log\log p}\right). \tag{1}
$$
The [previous bound](lower-overlap.md#5-simultaneous-separation-of-two-endpoints) gave $p^{-\eta}$ for each fixed $\eta>0$. Here the exponent loss tends explicitly to zero. The threshold can be very large. This concerns the ends of the lower interval and does not settle the interior.

The main tool is an exact identity. Instead of adding a ratio and its inverse, compare the ratio with an unrelated reference. This preserves the direction of each edge. It makes one count constant across a long consecutive range of multipliers. The first multiple of $2p$ reached by those multipliers detects a jump of a reciprocal floor.

![Odd multiples near the first crossing of twice the modulus](directed-lists.svg)

## 1. Keep one direction

For odd $d$ let $\rho_d(x)$ be the unique odd integer in $[1,d-1]$ congruent to $\pm x\bmod d$ for a unit $x$. Define
$$
 N_d(L,u)=\#\{1\le y\le L:(y,2d)=1,\quad \rho_d(uy)<y\}.
$$
Allow empty lists. For **any** $M$ as above,
$$
 N_m(X,u)+N_M(Y,u)+N_M(Z,u)=c\pmod2\qquad ((u(u^2-1),m)=1) . \tag{2}
$$
The bit $c$ does not depend on $u$. There are no such tests when $3\mid m$.

Indeed compare two admissible multipliers $u,w$. At a primitive root $z$ of order $m$ or $M$, put $c_i=z^i+z^{-i}$ and take the unit
$$
                   \frac{c_1-c_u}{c_1-c_w}.
$$
Each difference factors as $z^{-1}(1-z^{1+u})(1-z^{1-u})$ with $u$ replaced by $w$ in the denominator. Ratios of corresponding factors and their inverses are integral by geometric sums since all exponents are units. Pair the product at both levels with the norm element as in [the proof of the overlap formula](lower-overlap.md#2-the-two-levels-have-equal-total-sign-bits). The product reduces to a square above $q$ since the lower unit reduces to the $q$th power of the upper and the denominators are nonzero. Other finite symbols are trivial by the same even valuations and congruence modulo four. Simultaneous conjugation accounts for the common rescaling of the sign prefix.

The full upper sign sum vanishes. To see this, for each unit pair at $M$ choose one representative $i$ and take every unit $x\bmod m$ with $x\equiv i\bmod M$. With $v=z^q$, for each exponent $a=1\pm u,1\pm w$,
$$
 \prod_x(1-z^{ax})=\frac{1-v^{ai}}{1-v^{eai}} .
$$
Indeed all lifts give the numerator and deleting the unique multiple of $q$ gives the denominator. This ratio is 1 for $e=1$ and $-v^{ai}$ for $e=-1$. The product of the ratios for $a=1\pm u$ is therefore independent of $u$. The full lower sign sum vanishes after the even repetition $q-1$.

Thus the sum on the upper prefix equals the sum of lower signatures over that prefix modulo two. On the lower side complete $M$-blocks contribute zero, reflection of the partial block leaves the prefix through $D$, and deleting multiples of $q$ adds the prefix through $J$ since $q\equiv\pm1\bmod M$. Complement the upper prefix, and both lower prefixes together. The two full lower sums cancel each other. At modulus $d$ the omitted ordinary representatives $x$ become $y=d-2x$, giving exactly the stated three odd lists. The bit for $c_1-c_u$ records $|ux|_d<x$ by cosine monotonicity, where the bars denote least absolute residue magnitude. This is $\rho_d(uy)>y$. In the sum for $u,w$ both comparisons can be reversed since neither can tie. This proves (2).

For coprime positive $a,b$ giving an admissible $u=a/b$ by modular division, assume $(a+b)X<m$ and $(a+b)Y<M$. Write $U_d(T)$ for the number of positive integers through $T$ coprime to $2d$. Then
$$
 N_M(Z,a/b)=c+[a<b,\ ab\text{ odd}]\big(U_m(X/b)+U_M(Y/b)\big)\pmod2. \tag{3}
$$
In either short list a hit requires $ay=bz$ over the integers with $z<y$, by no wrap. Thus $(y,z)=(bj,aj)$ for a positive odd unit $j$. In particular the lower count is constant for **all** admissible positive integer multipliers in this range. Adding the count for the inverse would lose this conclusion.

## 2. Reciprocal phases at a shrinking exponent

Here is the quantitative ingredient. Let $P\to\infty$ and
$$
 \exp(9\log P/\log\log P)\le T=P^{o(1)}.
$$
Over the integers $t$ in a fixed positive-length interval $aT<t<bT$ with $0<a<b$ and in any fixed progression, $A/t$ is uniform modulo any fixed period in the limit whenever $P^{\sigma}\le |A|\le P^2$ for fixed $\sigma>0$.

We give details since a fixed number of differences no longer works uniformly. By Weyl's criterion absorb any fixed nonzero frequency and period into $A$. Put $H=|A|/T$ and $\ell=\lceil2\log H/\log T\rceil$. Then $\ell\to\infty$, $\ell\le(4/9+o(1))\log\log P$ and $H^{1/\ell}=T^{1/2+o(1)}$. Work in the progression parameter, so the phase is $A/(hn+r)$ with fixed step $h>0$. Apply $\ell-2$ van der Corput differences using shifts up to $R=\lfloor T H^{-1/\ell}\rfloor$. Discard shifts below $R H^{-1/\ell^2}$ at each stage.

For retained shifts $h_i$ the second derivative of the resulting phase has constant sign and absolute value between
$$
  \exp(\pm O(\ell\log\ell))\, H T^{-\ell}\prod_{i=1}^{\ell-2}h_i
$$
in the sense of upper and lower multiplicative bounds. This follows by integrating the $\ell$th derivative over the shift box, since $\ell R=o(T)$. Thus the second derivative has size $\lambda$ up to a factor $\exp(O(\ell\log\ell))$, with
$$
           T^{1/2+o(1)}\le T^2\lambda\le T^{1+o(1)}.
$$
Indeed the lower exponent of $H$ in $T^2\lambda$ is $2/\ell-(\ell-2)/\ell^2\ge1/\ell$. The classical second derivative test, splitting into dyadic sizes if needed by monotonicity, bounds the sum divided by $T$ by $T^{-1/4+o(1)}$.

For precision, if $B_j$ is the supremum of absolute sums after $j$ retained differences divided by $T$, the usual shift inequality gives
$$
 B_j^2\le C\big(R^{-1}+H^{-1/\ell^2}+B_{j+1}\big)
$$
with $C$ independent of $\ell$. This follows by Cauchy on the average of $R$ shifts with zero extension and using the trivial estimate for discarded shifts. Iteration gives $B_0\ll\exp(-c_0\log T/(\ell\,2^\ell))$ for an absolute positive exponent constant $c_0$ and fixed progression and interval. The exponent tends to minus infinity by the displayed upper bound on $\ell$. This proves the assertion.

## 3. The two ends

First take $M=p$ prime. By the [earlier simultaneous estimates](lower-overlap.md#5-simultaneous-separation-of-two-endpoints) and the constant-prefix exclusion, along any unbounded sequence of failures under consideration we have $X\ge q$, $1\le Y\le X/q$, $p\ge m^\varepsilon$ and $D,Z=p^{1-o(1)}$. The latter follows by taking arbitrarily small exponent losses there. Thus (3) applies at all distinct positive coprime $a,b=p^{o(1)}$.

Suppose first $Z/p\le\exp(-10\log p/\log\log p)$. Put $T=p/Z$. For $s$ in $(5T/4,7T/4)$ let $t=2s-1$. For odd $1\le y\le Z$,
$$
 \rho_p(ty)<y\quad\Longleftrightarrow\quad (s-1)y<kp<sy
                      \text{ for some integer }k.
$$
Indeed the odd representatives differ up to sign by a multiple of $2p$. Here only $k=1$ can occur. With $L(x)=\lfloor(x+1)/2\rfloor$, counting the positive odd integers through a nonnegative real $x$, this gives
$$
           N_p(Z,2s-1)=L(p/(s-1))-L(p/s).
$$
Both cutoffs are below $Z$ eventually and no endpoint ties. For instance $p=101$, $Z=17$, $s=8$ gives $12.625<y<101/7$, with the single odd hit 13. By (3) the displayed difference has fixed parity. Thus $L(p/s)$ has constant parity on the even $s$ in this interval, contrary to §2 with period four.

Suppose instead $1-Z/p=(2D+2)/p\le\exp(-10\log p/\log\log p)$. Put $T=p/(2D+2)$ and take even $t$ in $(5T/4,7T/4)$. By (3), $N_p(Z,t)+N_p(Z,1/t)$ is even. This sum counts all overlaps in the odd list, since the inverse accounts for the other direction. Returning to ordinary representatives gives the overlap of the complement of the prefix through $D$. Its parity equals $(p-1)/2$ plus the ordinary prefix overlap, since both copies of the prefix weight cancel. But $(t+1)D<p$ and the latter count is exactly $\lfloor D/t\rfloor$. Its parity cannot be constant by §2 with period two. This proves (1).

## 4. A composite extension

In (1) one may replace $p$ everywhere by $M$ if every prime factor of $M$ is at least $m^\kappa$ for some fixed $\kappa>0$. Indeed this bounds the number of prime factors, so the preliminary estimates still hold. Every small positive slope used above and its neighbors are units, as are the denominators of the inverse slopes. Replace $L(M/s)$ by the count of odd units through $M/s$ and $\lfloor D/t\rfloor$ by the count of units through $D/t$ modulo $M$, with the full weight now $\varphi(M)/2$.

In either count write inclusion-exclusion over $d\mid M$. The leading numerator $A=M$ or $D$ remains $M^{1-o(1)}$. The term for $d=M$ vanishes. For $1<d<M$, $A/d\ge M^{\kappa/2}$ eventually, while $A/d=o(A)$. On a subsequence fix the number of terms and take a weak limit of their joint phases modulo four. Each coordinate is individually uniform by §2. The leading coordinate is independent of all the others since every fixed Fourier combination involving it with nonzero frequency has numerator asymptotic to a nonzero constant times $A$ and §2 applies. Thus all parity discontinuities have limiting probability zero, and both leading parities occur independently of all other counts, the required contradiction.

The [finite audit](audit_directed_lists.py) tests the signed comparison with its original discrepancy retained, the short-slope formula and the first crossing. [Lean](DirectedLists.lean) checks the local crossing inequality and uniqueness of the possible multiple in §3. Neither checks reciprocity or the analytic estimate. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
