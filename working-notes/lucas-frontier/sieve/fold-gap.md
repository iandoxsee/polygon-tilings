# Separating neighboring cells when the largest prime repeats

**Proof draft.** Suppose $N=Mq^e$ is odd, $M>1$, $q$ the largest prime, $q\nmid M$, $e\ge2$. Put $d=N/q$. Assume the [sign vectors](spacing.md) separate all prefix cells at $d$, identifying the empty and full prefixes. This hypothesis holds, for example, for $d\le15001$ by the exact computation there.

If two different cells at $N$ have equal vectors, let $j_1,j_2$ be the first and last retained unit positions in their gap, and $V=j_2-j_1$. Then
$$
                     V^2>(1-2/q)d .
$$
This is a bound on **integer span**. The [unconditional factorial bound](spacing.md) instead counts the unit positions. At $N=3\cdot 67^3$, the lower test at $13467$ is available and the bound forces $V\ge115$.

![Positions 74 and 76 at conductor 375 give equal bits at multiplier 2 and opposite bits at multiplier 42.](fold-gap.svg)

For example, the gap from cutoff 73 to 76 at $N=375$ contains only the units 74 and 76. At multiplier 42 their bit sum is one. At multiplier 45, congruent to 42 modulo 3 and divisible by 5, their bit sum vanishes. The sieve therefore separates the cells.

## 1. The smaller modulus pairs the gap

Suppose $V^2\le(1-2/q)d$. Write $F(a)$ for the sum of $W_N(aj)$ over the gap. The [projection at a repeated prime](grid.md#3-removing-a-repeated-prime) shows that the folded prefixes at $d$ have the same vector. By hypothesis they either retain the same units or are opposite extremes. In the latter case each unit pair modulo $d$ occurs oddly in the gap, by the same folding (applied to its indicator).

To represent all opposite unit pairs one must have at least $\varphi(d)/2$ positions. For $d=15,21$, the displayed span bound gives respectively $V\le3,3$, and at 15 four consecutive units cannot occur since one is a multiple of three. For other $d$ the inequality $\varphi(d)/2\ge\sqrt d+1$ follows from $\varphi(d)/\sqrt d=\prod_{p^a\parallel d}(p-1)p^{a/2-1}$, whose minimum outside 15 and 21 on these conductors is $20/\sqrt{33}$.

Thus every opposite pair occurs evenly. Since $V<d$ there are no repeated residues. The sum of two paired positions is a multiple of $d$, and $2V<d$ makes this the same multiple $ld$ for every pair. We have $1\le l<q$ and the positions come in pairs $(ld\pm v)/2$ with distinct positive $v$ of one parity up to $V$. In particular $V>0$.

Now $F(qa)=0$ by these pairs, including at multiples of $N$ in the argument. Every residue modulo $M$ has a nonzero representative divisible by $q$ since $e\ge2$. Hence $B_N F=0$ implies $F(a)=0$ everywhere.

## 2. A multiplier that sees just one pair

Put $r=1$ for $V\le2$. Otherwise let $r$ be the largest odd positive integer at most $q-q/(V-1)$. Choose the first integer $u>rd/(2V)$ satisfying
$$
                  ul\equiv(q-r)/2\bmod q .
$$
It exceeds the lower bound by at most $q$. We claim
$$
                  rd/2<uV<(2q-r)d/2,\qquad
                  u(V-2)<rd/2 .
$$
For $V\le2$ use $d\ge3q$ directly. Otherwise it suffices that
$$
        q\le (q-r)d/V,\qquad q\le rd/(V(V-2)),
$$
as equality at a half-integer is impossible. The first follows from $q-r\ge q/(V-1)$ and $d>V^2$. For the second, $r\ge(q-2)(V-2)/V$. Indeed rounding down loses less than two, which proves the estimate when $(q-4)V\ge2(q-2)$. At the remaining $(q,V)=(5,3),(5,4),(5,5),(7,3)$ the choices are $1,3,3,3$ respectively. Now use $V^2\le(1-2/q)d$.

In $F(2u)$, replace $W_N(x)$ by $x$ plus the nearest integer to $x/N$ modulo two. The two linear terms of each pair cancel. The arguments being rounded are
$$
                    ul/q\pm uv/N .
$$
The center has fractional part $(q-r)/(2q)$. The inequalities ensure that only the positive shift for $v=V$ crosses a half-integer, and only one. Thus $F(2u)=1$, a contradiction.

The lower separation hypothesis matters here. Projecting to a smaller modulus with only the two extreme cells known to be unique does not justify pairing an arbitrary gap.


## 3. Detecting a pair inside the gap

A stronger bound follows by watching a single pair change parity. Put $H=d/q$. Suppose $V+1<\varphi(d)/2$ and $2V<d$. Section 1 still forces a reflection. Choose **any** $x$ of the same parity as $V$ with
$$
  1\le x\le V,\qquad (x,d)=1,\qquad x(x+2)\le H.
$$
Then
$$
                 V\ge\frac{(2q-1)xH}{H+2x}. \tag{1}
$$

Indeed all distances $v$ up to $V$ of this parity coprime to $d$ occur, since $d$ and $N$ have the same prime factors. Take the consecutive multipliers $u_-,u_+$ on either side of $d/(2x)$ satisfying $ul\equiv(q-1)/2\bmod q$. Both are positive since $d/(2x)\ge q(x+2)/2$. If (1) fails then $u_+V<(2q-1)d/2$, so the rounding computation of §2 gives
$$
              F(2u)=\#\{v:2uv>d\}\pmod2
$$
at each multiplier. The threshold at $x+2$ is below $u_-$ since $d/(2x)-d/(2(x+2))\ge q$. If $x>2$ the threshold at $x-2$ is still farther away on the other side. Only $x$ switches, contradicting vanishing at both multipliers.

In the example $N=3\cdot67^3$, we have $H=201$. The first bound gives $V\ge115$, so take $x=10$ for even span and 13 for odd span. This improves the conclusion to **$V\ge1210$**, also valid if either preliminary size restriction in this section fails.

As $H$ tends to infinity the lower separation hypothesis therefore gives
$$
                    V\ge(2-1/q-o(1))\sqrt N.
$$
Indeed $d=qH$, so $\varphi(d)\ge(q-1)\varphi(H)$ and $\varphi(H)=H^{1-o(1)}$. The preliminary size restrictions can fail only for spans already much larger than $\sqrt N$. Choose $x$ in the interval of length $H^{1/3}$ ending at $\sqrt H-1$. The bound of §2 ensures $x\le V$. Inclusion-exclusion with the parity prescribed counts
$$
 \frac{H^{1/3}\varphi(d)}{2d}+O(2^{\omega(d)})
$$
eligible integers. This is positive for large $H$, since $\omega(d)\le1+\omega(H)$ and the product of $k$ distinct primes exceeds $k!$, giving $2^{\omega(H)}=H^{o(1)}$. The same estimate bounds $H/\varphi(H)\le2^{\omega(H)}$. Now use (1).


## 4. Why the small grid rows alone cannot separate everything

Fix $m$ with at least two primes and largest prime $q$, let $N=mq^b$, $d=N/q$, and fix any bound $A$. For sufficiently large $b$, compare $K_1=d-1-m$ and $K_2=d+m$. The gap has units on both sides of $d$, yet both cutoffs fold to $m$ at level $d$. Every comparison using two multiples of $q$ agrees by reflection.

All the grid rows with $1\le a\le A$, $1\le c<q$ also agree. On the gap,
$$
                  |2aqj/N-2a|\le 2Am/d<1.
$$
Thus the set of odd labels passed in the [crossing formula](grid.md#4-a-finite-test-for-every-exponent) is the same for every position. For each label the surviving test depends only on $j\bmod m$, as does the base term. The gap comprises two whole periods and one extra nonunit, so each total vanishes. This gives actual collisions for this restricted list of tests, even if every lower-level row is used. The multiplier in §2 grows with $d$ and distinguishes the two cells.

The [independent check](audit_fold.py) evaluates both choices of multiplier directly on reflected gaps. It includes all eligible spans from 115 through 1209 for the stated example at the closest center of each parity.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and review. This proof has not been formalized.
