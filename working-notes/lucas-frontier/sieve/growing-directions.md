# How many directions can vary with the prime?

![Adding one independent condition at a time in three dimensions.](growing-directions.svg)

**Uniformity addendum to [Independent dilates](many-directions.md).** Retain all return hypotheses and notation there. All logarithms are natural unless a base is indicated. Fix $0<\sigma,\beta<1$. We can allow the order $n$ to vary with $q$ under the assumptions
$$
 2\le n\le (1-\beta)\log_2\log q,\qquad n\mid(q-1)/2,\qquad
 A_{n+1}\le q^{(1-\sigma)/f},\qquad f=\varphi(2n).
$$
For sufficiently large $q$ depending only on $\sigma,\beta$, failure still forces independence of the $n$ dilates modulo constants. In particular the factor $s$ discarded from the inversion condition in that note can grow whenever $n=s$ or $2s$ satisfies these hypotheses. This gives no infinitude claim for such $q$.

The obstacle is the number of terms in full inclusion-exclusion. There are two ways to avoid expanding unnecessary terms. At one prime only a limited number of independent equations can hold. Across primes it suffices to use a lower bound from a short initial segment of inclusion-exclusion.

## Geometric costs

Write $t=\log\log q$, $M=2^{n+1}$, $B=nM$, $\eta=\sigma/(2f^2)$ and $L=q^{1-\eta}$. Then $f\le n=O(t)$, $B=O(t(\log q)^{1-\beta})$ and **any fixed polynomial in $t$ times $B$ is $o((\log q)/f)$**.

The coordinates of powers of $\zeta$ of exponent at most $2n$ are bounded by $\exp(O(n^2))$. Indeed the coefficients of $\Phi_{2n}$ are at most $2^f$ in absolute value by expansion over roots, and each multiplication by $\zeta$ in the integral basis costs at most $1+2^f$ in maximum norm. The pigeonhole proof in §2 of the main note can use coefficients up to $\lceil q^{1/f}\rceil$. The unrestricted graph therefore has shortest length at least $\exp(-O(n^2))q^{1-1/f}$. In (4) the discrepancy is at most
$$
                   \exp(O(n^3)) q^{1-1/f}.
$$
Indeed the packing counts, parallelepiped diameters and boundary volumes in that proof cost at most $\exp(O(f\log(2f)))$ beyond the factor $(1+q/\lambda_1)^{f-1}$. The same holds for Minkowski's second theorem using the cube of side $2/\sqrt f$ inside the unit ball.

For each direction the partitions for a mixed difference have $O(2^n)$ pieces and exceptional positions by subdividing the shifted lists. The descending induction always takes its partition afresh from the next mixed difference, so these costs do not compound. When choosing a box as in §3, the discarded fraction conditional on the target is $O(BL/q)=o(1)$. The coefficient bounds above allow sides $\exp(-O(n^2))L$, so the volume loss is at most $\exp(O(n^3))$.

## A lower bound for the simultaneous avoidances

As in §3, fix a vector modulo $a_0$ formed from the primes of $a$ at most $B$. Its cost is $a_0^f\le\exp(f B\log B)$. Further impose, if needed, one target form at each of at most $n+1$ larger primes, with combined cost at most $A_{n+1}$. These base congruences define the probability space for computing the local factors in (4). The components at distinct primes are independent by CRT. At $p>B$ dividing $a$, the remaining forbidden event is the union of at most $B$ affine hyperplanes, restricting only nontarget forms if the target has been fixed there. Its probability $b_p$ is at most $B/p$ by pairwise surjectivity.

Put $P_*=\prod(1-b_p)$ and $\lambda=\sum b_p$. We have
$$
        \lambda=O(Bt),\qquad P_*\ge\exp(-O(Bt)).
$$
Indeed $\omega(a)\le\log_2(q+1)$ so the harmonic sum over these distinct primes is $O(t)$. For $B<p\le 2B$ each allowed fraction is at least $1/(2B)$, costing $O(B\log B)$ in the logarithm. For $p>2B$ use $-\log(1-b_p)\le 2b_p$.

Use the Bonferroni lower bound through odd order $K$ just above $CBt$, for a sufficiently large absolute $C$. Its main-term multiplier in (4) is at least $P_*/2$. Indeed the difference from $P_*$ is at most the next elementary symmetric sum, bounded by
$$
       \lambda^{K+1}/(K+1)!\le(e\lambda/(K+1))^{K+1}\le P_*/2.
$$
If there are fewer primes than this order one uses the full sum.

To bound the discrepancy, express the union of hyperplanes at a single prime as a signed sum of affine subspaces. Start with the complement. Process the hyperplanes in order. A term on an affine space $X$ vanishes if the new hyperplane $H$ contains $X$, stays unchanged if they are disjoint, and otherwise becomes the difference of terms on $X$ and $X\cap H$. On each surviving path one can choose the intersection branch at most $f$ times because each such choice lowers dimension. Thus the union needs at most $1+\sum_{r=0}^f\binom Br$ terms, counting multiplicities. This works inside a conditioned target fiber too.

Across the truncated sum the number of lattice counts is at most
$$
 \exp\big(O(K(t+ f\log(B+1)))\big)=\exp(o((\log q)/f)).
$$
Consequently the count is bounded below by a main term at least
$q^{1-f\eta-(1-\sigma)/f-o(1/f)}=q^{1-1/f+\sigma/(2f)-o(1/f)}$
less an error of size $q^{1-1/f+o(1/f)}$. We can still discard the at most $2^n$ exceptions. The parity argument and the minimal-intersection argument of §3 now work unchanged.

## The final short interval

In §4, the sparsity assertion uses $nL/q=o(1)$. The norm bound there gives shortest length at least $q^{1/f}/\sqrt2$, so the existence of a companion implies $R\gg q^{1/f}$ with an absolute constant by the sixth-grid locations. A single translate of the unit indicator in this interval has at least $R\exp(-O(t))$ hits. To see this, repeat the odd Bonferroni bound above with $b_p=1/p$ at every $p\mid a$, and order just above $Ct$. Each intersection of exclusions is one residue class and costs at most one in rounding. The total error $\exp(O(t^2))$ is negligible since $\log R\gg(\log q)/f$. This replaces the full inclusion-exclusion error $2^{\omega(a)}$, which need not be small enough here.

Yet the companion rectangles supply only $O(n(1+Rq^{-1/f}+R^2/q))$ hits in all. Dividing by $R$ gives $O(n(q^{-1/f}+q^{-\eta}))$, smaller than $\exp(-C't)$ for every fixed $C'$. This is the required contradiction.

This is an asymptotic proof draft. The [finite audit](audit_growing_directions.py) checks the signed expansion and truncation on small examples. It cannot validate the asymptotics. No Lean verification or priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and checks.
