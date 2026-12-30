# No upper bound on the larger index prime

**Proof draft for independent review.** Let $P,Q$ be coprime nonzero integers with $Q\equiv2\bmod4$. Put $U_0=0$, $U_1=1$, $U_{n+2}=P U_{n+1}-Q U_n$. Take odd index primes
$$
 20000\le p<q,\qquad q\not\equiv\pm1\bmod p.
$$
For $p\le104976$ use the [all-directions result](six-symmetries.md#5-removing-the-test-at-small-primes-for-every-direction). For larger $p$ assume one of the following [sign tests](two-prime-map.md).

* A power of two is $-1$ modulo the odd part of $p-1$, allowing modulus one.
* For the [signature period](sparse-steps.md#2-the-period-from-a-single-prime), $(p-1)/t_p\ge6$, or this ratio is four and $q^2\not\equiv-1\bmod p$.

**Claim.** For every $a,b\ge1$, $c\ge0$, a prime $\ell\nmid P^2-4Q$ first divides the sequence at $n=2^c p^a q^b$ and occurs there to odd order. Both signs of the discriminant are allowed. There is **no size bound or signature test at $q$**. In particular, for each of the 7,760 primes from 20,000 to 104,976 the conclusion holds for **every** larger prime outside the two excluded residue classes. For example, fix $p=20011$. Whatever the size of $q>20011$, it suffices to check $q\bmod20011\notin\{1,20010\}$.

The [earlier proof](smooth.md) estimated how often a modular inverse lies in a short interval. This became difficult when $q$ grew very fast. Instead we ask for approximate congruences at several moduli that share a large factor. Their errors are then identical. We use this twice, first to produce a divisor of a small remainder, then to show that it would have to divide $q$ itself.

![How the common divisor makes a small error propagate.](unbounded.svg)

## 1. What a failure would give

Use the [two-prime reduction](two-prime-map.md#the-explicit-bound), including the [weaker sign test](six-symmetries.md). The residue exclusion makes the possible old valuation even. The reductions handle real roots and the preliminary cases separately. In the remaining cases, if no witness exists, the two terminal cutoffs are impossible. Thus there is a nonempty list
$$
 S=\{0<x<K=eLp : p\nmid x,\ \ x\text{ odd if }e=2\},
 \qquad L\ge1,\quad e\in\{1,2\},\quad K<q.
$$
Here $x$ ranges over integers. We use two consequences on units modulo $m=pq$, identified up to sign.

1. Every multiplicative translate of $S$ meets $S$ in an even number of classes.
2. For every positive odd unit $u$ modulo $m$,
$$
                 \sum_{x\in S}\lfloor ux/m\rfloor =0\bmod 2.             \tag{1}
$$

For the second use [the sine-unit argument](third-cutoff.md#1-the-exact-obstruction) with $x=1$ in its notation. Each signature has even weight at this composite conductor. Its multiplicative translates have the same weight, and are differences of two sine signatures by the floor identity for odd lifts. Thus the orthogonality is preserved on complementing or rescaling, including the change to the odd list. There are no omitted multiples of $q$ in $S$.

Write $H=\lfloor q/K\rfloor$. By [the two-slope result](clipped.md), $150(H+1)\ge p$, hence $H\ge133$ for $p\ge20000$. All decimal constants below denote exact rationals.

## 2. The sine tests locate the prime

Take any integer $H<b\le2H$. We show
$$
       q=pA_b+\delta_b,\quad eb\mid A_b,\quad |\delta_b|<2eb.             \tag{2}
$$
Moreover $|\delta_b|>b$ requires $\delta_b\equiv b$ or $-b\bmod p$, with the same sign as $\delta_b$.

Use $u=jq+b$ in (1), taking positive $j$ of the required parity and avoiding the classes $0,-b/q\bmod p$. These choices represent all other classes. As $bx<2q$, the floor is
$$
 \lfloor jx/p\rfloor+[x>q/b,\ jx\equiv-1\bmod p].
$$
The sum of the first terms has fixed parity. Indeed $x$ and $K-x$ pair without fixed points in $S$, and a pair contributes $jeL-1$. The second sum therefore has the same parity for every selected residue $x\equiv-1/j\bmod p$, that is, for all except possibly $0,q/b$.

When $p\mid b$ only zero is excluded, so any requirement below that $q/b$ equal a particular class modulo $p$ is impossible. Write $T=K-q/b$, which is nonintegral. List the positions $x$ above $q/b$ before deleting multiples of $p$. Remove complete cycles of $p$ terms. Within the residual cycle either the included classes or the omitted classes must lie in the exceptional pair, because all other counts have equal parity.

* For $e=1$ the list is $K-i$ for $1\le i\le\lfloor T\rfloor$. It starts modulo $p$ with $-1,-2$ and ends each cycle with $1,0$. Thus the residual length is $0,1,p-2$ or $p-1$. The length 1 requires $q/b=-1\bmod p$ and $p-2$ requires $q/b=1\bmod p$.
* For $e=2$ the list is $K-(2i-1)$ for $1\le i\le\lfloor(T+1)/2\rfloor$. It starts with $-1,-3$ and ends each cycle with $3,1$. Thus the residual length is $0,1$ or $p-1$. The length 1 requires $q/b=-1\bmod p$ and $p-1$ requires $q/b=1\bmod p$.

In either case write $T=epB+\eta$ by rounding the number of cycles to the nearer integer. Then $|\eta|<2e$. For $\eta>1$ only residual length 1 is possible, and $\eta<-1$ requires the indicated positive exceptional class. Taking $A_b=eb(L-B)$ and $\delta_b=-b\eta$ proves (2) and the additional assertion.

**Small ratios.** If $H<666$, the $\delta_b$ agree for all $H<b\le2H$. Indeed any two differ by a multiple of $p$, of magnitude below $16H<p$. Let $\delta$ be this value and $A=(q-\delta)/p$. Taking $b=H+1,H+2$ gives $|\delta|\le H+2$, since these two consecutive values cannot both satisfy the exceptional same-sign congruence. The residue assumption gives $|\delta|>1$. A prime divisor of $\delta$ divides some integer $b$ in $(H,2H]$ (take the first multiple above $H$), hence divides $A$ by (2). This is impossible since it would divide $q$. Thus $H\ge666$.

## 3. A common remainder

For every even integer $h\in[1.25H,1.75H]$, besides (2) we have
$$
              L\equiv u_h\bmod h,\qquad |u_h|\le 3h/(2p).               \tag{3}
$$
Use just the first count of [the complete-strip argument](full-strip.md#2-complete-strips) with $g=1$. The line $hx-y=q$ admits the entire range $|y|<K$ before the unit restrictions. Its count, imposing oddness of both coordinates for $e=2$, differs by at most one from $2K/(eh)$. The $x$ values form a progression of step $e$. Except in at most two classes modulo $p$ each count is even, so the total differs by at most two from a multiple of $2p$. This gives (3).

Call a positive integer smooth here if every prime factor is at most 165. For each such $s\le H/4$, let $n_s$ be the largest power-of-two multiple of $s$ at most $H/4$, so $H/8<n_s\le H/4$. Take $h_s$ to be the nearest even multiple of $n_s$ to $1.5H$, breaking ties either way. It is in the required interval. When $s'=s/l$ removes a prime $l$, the common divisor of $h_s,h_{s'}$ is at least $n_s/l>H/(8\cdot165)$, since $n_{s'}$ is a multiple of $n_s/l$.

The two values of $u$ differ by a multiple of that common divisor, yet by at most $5.25H/p$, hence agree. The two values of $\delta$ differ by a multiple of $p$ times the divisor, yet by less than $14H$, so also agree. Removing factors down to 1 gives integers $u,A,\delta$ with
$$
        q=pA+\delta,\qquad |u|\le 2.625H/p,\qquad
        s\mid A,\quad s\mid L-u\quad(s\text{ smooth},\ s\le H/4).
$$

We can sharpen the bound on $\delta$. Let $D$ be the largest power of two at most $H/64$. Take the first two multiples $b$ of $D$ strictly above $H$. Each satisfies $b\le1.032H$ and shares a divisor at least $D>H/128$ with $h_1$. Hence each $\delta_b$ equals $\delta$ by the same comparison. They cannot both require the exceptional same-sign congruence of §2, since $p\nmid D$. Thus
$$
                         |\delta|\le 1.032H.                          \tag{4}
$$

In fact $u=0$. Otherwise let $W=ep|u|$, so $p\le W\le5.25H$. Choose an odd smooth $s$ in $(W/22,W/21)$. To do so take the largest power $3^j\le W/(21\cdot50)$ and multiply by an odd integer in $(W/(22\cdot3^j),W/(21\cdot3^j))$. The upper bound is between 50 and 150, and the width exceeds two. Then $s<H/4$.

As $(s+1)K<pq$, overlap with multiplication by $s$ simply counts the permitted positions below
$$
                     K/s=epB\pm W/s,\qquad B=(L-u)/s .
$$
Here $B\ge0$ since $K>0$ and $W/s<22<p$. Below $epB$ there are $B(p-1)$ positions. Adding or removing the last part changes the count by 21 for the ordinary list or 11 for the odd list, by reflection about $epB$ in the subtraction case. Both contradict even overlap.

Consequently **every smooth $s\le H/4$ divides both $A$ and $L$**. The residue exclusion gives $|\delta|>1$. Choose a prime $r\mid\delta$. Then $r\ne p$ and $r>165$, since otherwise it would divide $q$ as well and $|\delta|<q$.

## 4. Only one line at a time

Take $d$ the least power of three, including 1, such that $h=rd>0.375H$. By (4) we have $h\le1.125H$ and $d\le H/4$.
Take any even $g$ with
$$
        0.63H<g<0.87H,\qquad (g,ph)=1,\qquad dg\mid A,\quad dg\mid L .
$$
As $|h-g|\le H$ and $1.005H<h+g<2H$, all the hypotheses of the [clipped progression count](full-strip.md#3-a-small-remainder-of-the-prime) apply. Specifically, take the multiplier $h/g$ modulo $q$ and $(h-q/a)/g$ modulo $p$, for $a\ne0,q/h\bmod p$. Each signed hit has exactly one orientation with $hx-gy=q$, since zero is excluded modulo $p$ and $|hx-gy|<2q$. This line gives a progression of $x$ of step $eg$ in $((q-gK)/h,K)$ before the class restriction $x=a\bmod p$. For $e=2$ the equation forces $x$ odd and $y$ alternates. The two excluded classes prevent a zero coordinate modulo $p$. As in §3 the count is within two of a multiple of $2p$. Thus
$$
       |(h+g)eL-A-2ehgB_g|\le(3ehg+|\delta|)/p
$$
for some integer $B_g$.

Divide by $dg$ and use $h=rd$. We obtain integers
$$
      x_g\equiv c_0-\frac{A}{dg}\pmod r,\qquad
      |x_g|\le 6.1r/p,\qquad c_0=eL/d.                                  \tag{5}
$$
Indeed $|\delta|\le1.032H<0.1hg$. We will force $r\mid A$ by varying $g$.

## 5. A chain of denominators

If $666\le H<768$ simply take $g=500,520$. They lie in the required range, are coprime to $ph$, and their prime powers are at most 125, with no factor 3. Thus $dg$ divides both $A$ and $L$. Since $6.1r/p<1$, both $x_g$ vanish. Multiplying (5) by $g$ and subtracting gives $20c_0\equiv0\bmod r$, hence $r\mid A$, impossible since $r\mid q$ would follow.

Now take $H\ge768$. Let $G_{\ast}$ be the largest power of two at most $H/96$. It is at least eight. Choose $k_{\ast}$ prime to 30 with
$$
             0.63H<g_{\ast}=k_{\ast}G_{\ast}<0.696H .
$$
The interval for $k_{\ast}$ has length at least $6.336$ and consecutive integers prime to 30 have gaps at most six. We have $60<k_{\ast}<134$. Both $g_{\ast}$ and $g'=5g_{\ast}/4$ meet §4. Indeed they are even and prime to $3rp$. Each prime power in either is at most $H/4$ and smooth, so §3 gives the required divisibilities, using coprimality with $d$. By (5),
$$
              c_{\ast}:=5x_{g'}-4x_{g_{\ast}}\equiv c_0\bmod r,\qquad
              |c_{\ast}|\le 54.9r/p .
$$
For every available $g$ write $y_g=c_{\ast}-x_g$. Thus
$$
            |y_g|\le61r/p,\qquad g y_g\equiv A/d\bmod r .
$$
If consecutive choices $g,\tilde g$ share a divisor $D$ with $(g+\tilde g)/D<310$, then $g y_g=\tilde g y_{\tilde g}$ as integers. Indeed after division by $D$ their difference is a multiple of $r$ since $r\nmid D$. Its magnitude is below $18910r/p<r$.

For $j=0,\ldots,J$, with $5^J\le H/180<5^{J+1}$, take $G_j$ the largest power-of-two multiple of $5^j$ at most $H/45$. It is divisible by four and $G_j>H/90$. Use the first two integers $k$ prime to 30 in
$$
            0.63H/G_j<k<0.87H/G_j .
$$

The interval has length at least $10.8$. In the reduced residues modulo 30, two successive gaps sum to at most ten. Thus both choices exist, are between 28 and 79, and are coprime to one another since they differ by 2, 4 or 6. For either choice the number $g=kG_j$ meets §4, by the same prime-power check as before.

Join $g_{\ast}$ to the first pair using the common divisor $G_{\ast}>H/192$. Here the ratio sum is below $(0.696+0.87)192<310$. At each level the two choices share $G_j$. To connect adjacent levels use one extra denominator
$$
            g=5G_j t,\qquad 0.63H<g<0.87H,\qquad 3\nmid t .
$$
The interval for $t$ has length at least $2.16$, so this is possible with $t<16$. This denominator is divisible by both $G_j$ and $G_{j+1}$, since successive ratios are $5/4$ or $5/8$. It meets §4 too. In particular its powers of two and five are bounded respectively by $g/5$ and $g/4$ since $4\mid G_j$. Other prime factors come only from $t$. On every such link the ratio sum is below $1.74\cdot90<310$.

All products $g y_g$ in this connected set thus equal one integer $Z$ with
$$
             |Z|\le0.87H\cdot61r/p < H^2/200 .
$$
But $Z$ is divisible by $G_0$, $5^J$ and both choices of $k$ at level zero. These are pairwise coprime and their product is above
$$
               (H/90)(H/900)\cdot29\cdot31>H^2/200.
$$
Hence $Z=0$ and $r\mid A$. Since $r\mid\delta$, it divides $q$, impossible for $1<r\le|\delta|<q$. This proves the claim.

## What survives without the smaller-prime test

Keep the coefficient, size and residue assumptions, but drop **both** prime sign tests. Let $T$ be the original folded cutoff on opposite pairs modulo $pq$ and $J=\lfloor T/q\rfloor$. A missing witness now requires
$$
                        1\le J < (p-1)/2 .
$$
Indeed in the projection at $p$ the word is $f_D(x)+f_J(x/q)$ with $D=\min(T\bmod p,p-1-(T\bmod p))$, as in [the two projections](cubic-collision.md#1-two-projections-and-a-common-cutoff). Here $f_D$ selects the first $D$ opposite pairs. The projected word is orthogonal to all translated sine signatures, whether or not it is known to be constant.

If $J=0$ or $(p-1)/2$, the second term is constant. Thus the middle-third sums against the first term are constant over all multipliers. The [dyadic prefix theorem](dyadic.md#the-interval-theorem) forces $D$ to be an endpoint too. The primitive-root signature of odd weight gives $D=J$. The same two lists of §1 now follow, and the rest of the argument used neither prime test. The terminal cutoffs are excluded by [the existing endpoint proof](comparable.md#2-three-multipliers).

The central difficulty without the test is therefore an interior cancellation between two nonconstant intervals in the projection at $p$. The proof does not settle that case, the two excluded residue classes in general, or other coefficient classes.

## Checks and dependencies

The [Python checks](audit_unbounded.py) verify the sine calculation for 27,225 lifts, the denominator choices at 19,407 values of $H$, and 111,031 comparisons of common divisors. These are diagnostic examples. No bound on $q$ is inferred from a finite search.

[TailParity.lean](TailParity.lean) checks the count in a partial period and the two-exception bound for arbitrary starting residue. The sharper arithmetic lemmas there apply to a progression starting at the step itself, as in the ordinary list after negation. The odd list starts at 1 after negation and uses the separate endpoint analysis in §2. [Transfer.lean](Transfer.lean) checks the initial ratio calculation and the equality across one link in §5, assuming the congruences and bounds. For its first lemma take $v=A/(5dg_{\ast})$, an integer since $dg_{\ast}$ and $5dg_{\ast}/4$ both divide $A$ and their least common multiple is $5dg_{\ast}$.

Run the following commands from this directory with Python 3.10 or later and the [Lean project](../../lean/) available.

~~~sh
python3 -B audit_unbounded.py
cd ../../lean
lake build FirstPrimes.AllSigns FirstPrimes.QuarterObstruction
lake env lean ../lucas-frontier/sieve/TailParity.lean
lake env lean ../lucas-frontier/sieve/Transfer.lean
~~~

The proof relies on the linked arithmetic drafts. It has no end-to-end Lean verification or priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs and checks.
