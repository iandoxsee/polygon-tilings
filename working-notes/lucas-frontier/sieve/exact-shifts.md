# Exact shifts at the upper end

**Proof draft.** Keep the hypotheses, notation and reductions of [the upper strip](upperstrip.md). We extend the tests to the two remaining classes $p\equiv1,7\bmod8$. Violating a stated necessary condition suffices for a witness, with no bound on either prime or on the Lucas coefficients. A surviving cutoff is undecided.

Write $h=(p-1)/2$ and $W(z)=|z|_p\bmod2$ on $\mathbb F_p$. The previous reduction gives a complete list of odd $x<2pb$ with multiples of $p$ removed. Either this is the entire list ($w=0$), or one endpoint $X=2pb+\delta$ is toggled ($w=1$), where $q=2pA+\delta$, $\delta=\pm1$, $A\equiv b\bmod4B$, $B=2^{v_2(b)}$. For the complete list $2pb<q$. However when $w=1$ and $\delta=-1$, $A=b$ would give $X=q$, the formal deletion of $q$. We treat this boundary separately by leaving it undecided. For $\delta=1$ we necessarily have $b<A$.

## Complete lists

For $w=0$ the following conditions each suffice.

* $q\equiv\pm1\bmod8B$.
* There is an even divisor $D$ of $q+\tau$, $\tau=\pm1$, with $p\nmid D$ and $H=\lfloor2pb/D\rfloor\not\equiv0,h,-1\bmod p$. Require also that either $q\not\equiv\tau\bmod p$ or
$$
 C=bh+\sum_{1\le i\le H,\ p\nmid i}(pb-Di/2)
$$
is even.

For example, if $q\not\equiv\pm1\bmod p$ and some **even** divisor $D<p$ of either neighbor of $q$ does not divide $4b$, there is a witness. Indeed $2b/D$ is at distance at least $1/D$ from every half-integer.

## Why these shifts work

The complete list contributes the following bit for $k=1,\ldots,p-1$, $y=1/k$ in $\mathbb F_p$ and $r=(q+\tau)/D+kq$,
$$
 F(k)=\sum_x\left\lfloor\frac{rx}{pq}\right\rfloor
 = C+G(y)+G(y+D)\pmod2,\qquad
 G(y)=\sum_{i=1}^H W(iy/2).
$$
This equality holds even if $p\mid D$ or $p\mid r$. Indeed the numerator in the floor on denominator $Dp$ is $(1+Dk)x+\tau x/q$. Dropping the last summand is exact, since $x<q$ and the integer part before division is odd. Starting from $\lfloor kx/p\rfloor$ gives $bh$ in total by pairing $x$ with $2p-x$ in each block of length $2p$. The extra crossings occur at $Di<x$ with $kx\equiv-i\bmod p$. Each $i$ prime to $p$ thus counts the integers $0\le j<L_i=pb-Di/2$ with $2j+1\equiv iy\bmod p$, on writing $x=2pb-(2j+1)$. The identity
$$
 W(z)+W(z-1)=1+[z=1/2]\pmod2
$$
follows by moving one step on the circle of least residues. Summing it from $z=iy/2$ down through $iy/2-L_i+1$ gives $L_i+W(iy/2)+W(i(y+D)/2)$. This proves the formula.

For $w=0$ equation (1) in the earlier note requires $F(k)=0$ except possibly for $p\mid r$. If $C$ is odd, the fixed point $y=-D/2$ gives one, and $Dr\equiv\tau-q\bmod p$ there. If $C$ is even, reflection $y\mapsto-D-y$ preserves $F$ and its fixed point gives zero. Thus for every $y\ne0,-D$, at least one point of the reflected pair gives the required equation or it is automatic at the fixed point. We obtain $G(y)=G(y+D)$ for all these $y$. Stepping from $D$ through $(p-1)D$ forces $G$ constant away from zero. Full periods cancel by opposite pairs and reflection of the remaining prefix gives length $\min([H]_p,p-1-[H]_p)$. A strictly intermediate length contradicts the [two-mask theorem](two-masks.md).

For $D=8B$ write $b/B=4m+a$ with $a=1,3$. Then $H=mp+\lfloor ap/4\rfloor$. The folded length is $\lfloor p/4\rfloor$. For $B>1$ each term in $C$ is even. Otherwise $C\equiv h+\lfloor ap/4\rfloor\bmod2$, zero for $p\equiv1,7\bmod8$. This proves the first test.

## A covering by short shifts

![The shift at two restricts the nearest multiple of twice the smaller prime.](exact-shifts.svg)

Here is a second test for $w=0$, with **no divisor selection**. Set
$$
 R=\frac{q}{2pb}>1,\qquad M=\text{the nearest integer to }q/(2p).
$$
For each integer $R<j<\min(2R,p/2)$, failure forces all three conditions
$$
 |q-2pM|<j,\qquad j\mid M,\qquad M/j\equiv b(h+1)\bmod2.
$$

In particular if $1<R<2$ then $j=2$ forces $q\equiv\pm1\bmod p$. If $R<p/4$, the least common multiple of **all** integers up to $\lfloor2R\rfloor$ must divide $M$. Indeed for each integer $1\le d\le R$ its first multiple above $R$ lies below $2R$ since $2R=q/(pb)$ is nonintegral. And if $3/2<R<p/4$, there are two consecutive integers in that window. Their quotients into $M$ cannot both be odd, so $b(h+1)$ must be even.

To prove the test take $r=kq+j$, $1\le k<p$. Relative to the same baseline $bh$ as above, the only extra crossings are odd $x$ with $q/j<x<2pb$ and $kx\equiv-1\bmod p$. There are
$$
 L=pb-n,\qquad n=\text{the nearest integer to }q/(2j)
$$
odd positions before removing multiples of $p$. In reverse order the relevant residues $-x$ run through $1,3,5,\ldots$. We need each nonzero residue to occur with parity $bh$, except possibly $1/k$ for the one omitted $k$ satisfying $kq+j\equiv0\bmod p$.

Write $L=mp+a$, $0\le a<p$. Full blocks toggle every residue. In a final block of length $a$ the zero lies at position $h+1$. If $2\le a\le p-2$, both the block and its complement contain at least two nonzero residues. This is impossible. If $a=1$, only $1$ is exceptional, forcing $p\mid q+j$. But $n\equiv-1\bmod p$ and $|q-2jn|<j$, so $q+j$ is strictly between $2j(n+1)-2j$ and $2j(n+1)$, impossible since $2j<p$. For $a=p-1$ the only missing residue is $-1$, forcing $p\mid q-j$. Here $n\equiv1\bmod p$ and $q-j$ lies strictly between $2j(n-1)$ and $2j(n-1)+2j$, again impossible. Hence $a=0$ and $m\equiv bh\bmod2$. Now $n=p(b-m)$ and $|q-2pj(b-m)|<j<p/2$, proving all three assertions.

## One toggle

**A uniform cutoff. Failure with a toggle forces $2A\le3b$.** In fact for $p\ge17$ it also forces $3\mid A$. In the rest of this section assume $b<A$. The inequality itself is automatic when $b=A$, where we make no divisibility claim.

Take $r=kq+3$, $1\le k<p$. In $y=1/k$ the only omission is $y=-\delta/3$. Cancel the baseline $\lfloor kX/p\rfloor$ of the toggle against $\lfloor kq/p\rfloor$ on the right, since their difference is even. The target adds one at $y=-\delta$ and $-\delta/2$ on retained indices. The toggle cancels the first if $3X>q$ and the second if $3X>2q$. The complete part contributes its constant $bh$ plus one prefix per active layer $i=1,2$ of odd $x$ with $iq/3<x<2pb$. As before, the layer counts occurrences of $iy$ in $1,3,5,\ldots,2L_i-1$ modulo $p$, with
$$
 L_i=\max(0,pb-\operatorname{round}(iq/6)).
$$

Suppose $2A>3b$. Then $2q>3X$ and layer two is empty. If $3X<q$, also layer one is empty since the largest complete entry is at most $X$, and the two uncanceled target points preclude constancy. Otherwise the only remaining target is $-\delta/2$. Values at $y=1,-1$ must agree, since neither is the omission or this target. But any nonempty proper final block in layer one contains $1$ and omits $-1$. Thus that layer is constant on nonzero residues, again impossible.

Now $2A\le3b$ and $b<A$. Both target changes cancel since $3X-2q=2p(3b-2A)+\delta>0$: at equality $b$ is even, which forces $\delta=-1$, but then $A=3b/2$ contradicts $A\equiv b\bmod4B$. Both layers have positive length. If $3\nmid A$, the residues of $L_i$ are within $5/6$ of $p/3$ or $2p/3$, by the rounding formula. Hence layer one differs at $y=1,-1$. Layer two cannot differ there for $p\ge17$: its final block would have to distinguish $2,-2$, requiring a length $h$ or $h+1$ modulo $p$ since $p-2,p+2$ occupy positions $h,h+2$. This contradicts the equality at $1,-1$.

Assume $w=1$ and $b<A$. For **every** even $D\mid q+\tau$ the same formula must give
$$
 C+G(1/k)+G(1/k+D)=
 \left\lfloor r/p\right\rfloor+
 \left\lfloor rX/(pq)\right\rfloor \pmod2
$$
at every $1\le k<p$ with $p\nmid r$. In particular take $D=2A$, $\tau=-\delta$. Then $r=p+kq$. The exact identity becomes
$$
 C+G(1/k)+G(1/k+2A)=1+\big[[-\delta k]_p\le T\big],\qquad
 T=\lfloor pX/q\rfloor . \tag{*}
$$
Indeed $p\nmid r$ for every such $k$ and $q\nmid r$. After removing even integer terms the two floors on the right are those of $1+\delta k/p$ and $X/q+\delta k/p$. If $\delta=1$ the second floor jumps when $p-k\le T$. If $\delta=-1$ the first floor vanishes and the second is negative exactly for $k>T$.

Consequently if $p\mid A$, only $T=0,p-1$ can survive. Otherwise the reciprocal interval $\{-\delta/k:1\le k\le T\}$ must agree with its reflection about $-A$ outside $0,-2A$. The fixed point also requires $C=1+\big[[\delta/A]_p\le T\big]\bmod2$. For example if $b$ is even then $C$ is even, so $T=0$ is impossible. These tests use a single shift of length $p-1$, independent of $q$. Other divisors may impose further restrictions.

Run `python3 -B audit_exact_shifts.py` for a direct check of the floor identities. The computations do not establish the general claims. These are paper arguments awaiting independent review. Ian Doxsee used Astra 6.3 extensively.
