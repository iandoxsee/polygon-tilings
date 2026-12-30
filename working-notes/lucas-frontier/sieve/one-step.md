# A gap at each end without a sign test on either prime

**Draft for independent review.** Let $p<q$ be odd primes, $p\ge20000$, $q\not\equiv\pm1\bmod p$. For coprime nonzero integers $P,Q$ with $Q\equiv2\bmod4$, consider failure of a first prime divisor of odd valuation outside $P^2-4Q$ at $n=2^c p^a q^b$, $a,b\ge1$, $c\ge0$ in the Lucas sequence $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$.

Let $T$ be the [folded cutoff](comparable.md#1-two-consequences-of-a-missing-witness) at $m=pq$. Then for **both**
$$
                         K=T,\qquad K=m-2T-2
$$
we claim
$$
                    p\le 24\lfloor K/q\rfloor^5.
$$
There is no signature test on either prime and no size comparison beyond $p<q$. For example, if $p>24\cdot10^5$, at least eleven complete blocks of length $q$ must fit on each of these two scales. This is a necessary condition on a failure. It does not rule out the middle of the range.

**Why look at a circle?** We perturb a slope so the correction at the $i$th crossing is a count in one residue class. As the class moves, the count changes at the ends of an interval. The deleted multiples of $q$ give two changes one step apart. After lifting the equalities and reading positions modulo one, these two changes cancel. The remaining two grids of endpoints determine the residues of the cutoff and of $q$.

![Endpoint grids and the cancellation of the deleted positions](one-step.svg)


## 1. Triangular sums

Use step $e=1$ in the first case and $e=2$ in the second. The list $S$ consists of $1\le x\le K$ with $x\equiv1\bmod e$ and $(x,m)=1$. The second list results from complementing the first and multiplying by $-2$ up to sign. The terminal cases and $\lfloor K/q\rfloor=0$ are already excluded by [the extreme-block argument](unbounded.md#what-survives-without-the-smaller-prime-test). Put $J=\lfloor K/q\rfloor$, and suppose towards a contradiction that $p>24J^5$. In particular $1\le J<p$.

As in [the common-remainder proof](unbounded.md#1-what-a-failure-would-give), the sum of $\lfloor ux/(pq)\rfloor$ on $S$ is even for every positive odd unit $u$, and the sum of $\lfloor vx/p\rfloor$ is even for every positive odd $v$ prime to $p$. The second statement uses the units of conductor $p$, with even relative degree $q-1$. Unlike the first statement it concerns a projection, not every possible multiple of $q$ in the first statement.

Take $u=jq+1$ with $j$ positive even, $p\nmid j$, $p\nmid u$. The sum of $\lfloor jx/p\rfloor$ has fixed parity by using $v=j+p$. The extra crossings have $jx+i\equiv0\bmod p$ for $1\le i\le x/q$. Write $R=-1/j\bmod p$. As $j$ varies this covers all residues except $0,q$. Thus
$$
 C(R)=\sum_{i=1}^J\#\{x\in S:iq<x\le K,\ x\equiv iR\bmod p\}
$$
has constant parity there. The strict bound holds since $q\nmid x$.


If $J=1$, the part above $q$ therefore cancels on every opposite pair at $p$ except possibly the class of $q$. Consequently the projection of $S$ agrees with the list of step $e$ through $q-1$ or through $q$, removing multiples of $p$ only. For $e=1$ this folds to the first $\min(t,p-1-t)$ pairs with $t$ the chosen bound modulo $p$. For $e=2$ the number of odds before deleting multiples of $p$ is $(q\pm1)/2$. Reduce it modulo $p$ to $s$. The list of $p$ odds pairs by reflection about $p$, with central term deleted, leaving the first $\min(s,p-s)$ odds. Division by two modulo sign turns these into the last that many pairs. Neither list is empty since $q\not\equiv\pm1\bmod p$. This contradicts the [dyadic prefix test](dyadic.md#the-interval-theorem) for proper prefixes or tails, and the odd-weight primitive-root signature for the full list.

## 2. Lifting the changes

Suppose $J\ge2$. For $R\ne0$ count first without deleting the multiples of $q$. Then remove the points
$$
              R=kq/i \qquad(1\le i<k\le J,\ k\equiv1\bmod e)
$$
modulo $p$, with multiplicity. Multiples of $p$ were automatically absent. At $R=0$ use the same unrestricted counting formula. Thus the unrestricted parity word plus these point masses is constant except possibly at $0,q$. Add point masses at those two places as needed to make it constant everywhere.

Take the sum of the values at $R$ and $R+e$ modulo two. Write $U=K$ (already $1\bmod e$), $s_i=(i-1)\bmod e$. For the $i$th interval the changes occur at
$$
 R=\frac{U-ej}{i},\qquad R=\frac{iq-s_i-ej}{i},
                 \quad 0\le j<i .
$$

Indeed the comparison shifts the counting interval by $ei$ and leaves just its two end blocks, with overlaps cancelling. The last allowed position at or below $iq$ before the unit restrictions is $iq-s_i$. A point mass at $a$ gives changes at $a,a-e$. Every position in this combined multiset occurs evenly.

Pair the changes at equal residues. Treat $U,q$ as variables and clear denominators of each equality. These integer affine equations have a simultaneous rational solution $(V,A)$ reducing to $(U,q)$ modulo $p$ with denominators prime to $p$. To see this, every position has the form $(bU+cq+d)/i$ with $b=0,1$, $0\le c\le J$, $-2i\le d\le0$. Thus after cross multiplication the three columns have bounds $J,J^2,2J^2$. All minors have size at most $12J^5<p$. Both coefficient and augmented ranks are unchanged modulo $p$, giving consistency over the rationals. Assign the free variables integer lifts of their given residues and solve on a pivot minor.

Now the paired changes cancel as **rational numbers**. Divide their positions by $e$ and reduce modulo one. All point masses disappear from the difference because the two changes are one unit apart. The first endpoint group for each $i$ becomes the complete set of solutions to $ix=V/e$ on the circle. The second group gives $i(x-(A-1)/e)=1/e$, since $i-s_i\equiv1\bmod e$. We obtain equality of the following two sums of indicators modulo two
$$
        \sum_{i=1}^J [ix=\alpha]=\sum_{i=1}^J [i(x-\beta)=c],
        \qquad \alpha=V/e,\quad\beta=(A-1)/e,\quad c=1/e\bmod1. \tag{1}
$$


## 3. Rigidity on the circle

We claim (1) forces $\alpha=c,\ \beta=0$ in $\mathbb Q/\mathbb Z$. For $J=2$ the unshifted set with parameter $\alpha$ has one point if $\alpha=0$, otherwise three with a unique antipodal pair. Comparing the singletons, or comparing the third points and doubling the antipodal pairs, gives the claim.

For $J\ge3$ consider the finite cyclic group containing all points in (1) and generated by them together with the parameters. Map it to the multiplicative group of $\overline{\mathbb F}_2$ with kernel the subgroup of order a power of two, by sending a generator to a root of order the odd part of the group order. Let $a,b$ denote the images of $\alpha,\beta$ respectively. The image of $c$ is one. Sum the first powers of the images of the points, then the third powers. A fiber of $ix=\alpha$ contributes zero for even $i$ by opposite pairing. For odd $i$ its images run through a translate of the $i$th roots of unity, so a power sum vanishes unless $i$ divides the exponent. Thus
$$
                 a=b,\qquad a^3+a=b^3(1+1)=0 .
$$
It follows that $a=b=1$. Both parameters have power-of-two order.

Write $l$ for the largest odd integer at most $J$, so $l>J/2$. Fix the odd component of $x$ to have exact order $l$ (decompose rational points into their odd and power-of-two components). Only the term $i=l$ contributes on each side, giving exactly one point on each. Thus $l\beta=\alpha-c$. In particular the order of $\beta$ divides the larger of 2 and the order of $\alpha$.


Let $D$ be the largest power of two at most $J$. If $\alpha$ has order $w>2$, the fiber with $i=D$ on the left has points whose power-of-two component has order $Dw$, unique to that term since $2D>J$. On the right the largest possible such order is $\max(2D,w)<Dw$. This contradicts (1). If $\alpha,c$ are different and both of order at most two, only the side with parameter $1/2$ has points of power-of-two order $2D$, again from the unique term $i=D$. Translation by $\beta$ of order at most two does not affect this distinction. Hence $\alpha=c$ and $l\beta=0$ gives $\beta=0$.

## 4. An unmatched position

It follows that $V,A$ are integers congruent to 1 modulo $e$. In particular $|A|\ge2$ since $q\not\equiv0,\pm1\bmod p$. Return to the lifted rational line before reduction modulo one. For each $i$ take the points $x/i$ for integers $x\equiv1\bmod e$ between $iA$ and $V$, excluding the smaller bound and including the larger. Add the point masses $kA/i$ for $i<k\le J$, $k\equiv1\bmod e$, and the chosen corrections at $0,A$. Its difference under translation by $e$ is exactly the lifted collection in §2, including when the two bounds have switched order. Its parity function must vanish, since it has finite support and is translation invariant.

If $e=2,J=2$, there are no deleted multiples. The second interval gives half-integers and the first gives integers. The second must therefore be empty, so $V=2A-1$. Since $|A|\ge3$, the first interval contains an odd integer other than $A$, impossible.


Otherwise put $B=|A|$ and let $k_0$ be the largest $k\le J$ congruent to 1 modulo $e$. Then $k_0\ge2$. Reflect all positions when $A<0$. In these coordinates the interval endpoints before division by $i$ are

| | Common end $W$ | Other end |
|---|---|---|
| $A>0$ | $V$ | $iB$ |
| $A<0$ | $-V-e$ | $iB-1$ |

The second row follows by replacing each bound by the position just before its reflection, still using the smaller-open, larger-closed convention (restricting to odd integers may skip another position). The largest deleted position is $k_0 B$, attained only at $i=1$.

Put $M=\max(W,k_0B)$. All positive contributions with $i\ge2$ are at most $\max(B,M/2)$. Thus if $W\ne k_0B$, the point $M$ occurs exactly once, from the larger of the first interval's far end and the largest deleted point. If $W=k_0B$ these two contributions cancel. Now $M-e$ belongs to the first interval and exceeds both $B$ and $M/2$ since $B\ge2$ for $e=1$, and $B\ge3,k_0\ge3$ for $e=2$. The next smaller deleted point at $i=1$ is at most $M-eB$. Hence $M-e$ occurs exactly once. Neither exceptional correction can change this. The contradiction proves the claim.

## Checks and limits

The [direct checks](audit_one_step.py) cover 27,348 residue jumps, 23,884 slope differences and 1,904 lifted intervals for each sign of $A$. For $2\le J\le10$, both values of $c$ and all parameters of denominator at most 24 they also make 583,200 comparisons of the two grids. Run with Python 3.10 or later and assertions enabled. These are diagnostics for the paper proof. The arithmetic inputs rely on the linked drafts. No end-to-end Lean verification or priority claim is made. Ian Doxsee used Astra 6.3 extensively.
