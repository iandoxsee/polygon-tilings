# A missing multiplier recovered by projection

**Proof draft.** Assume [the returning-prime hypotheses](lower-overlap.md), including complex roots, coprime coefficients, $Q\equiv2\bmod4$, odd radical $m=Mq$ with largest prime $q$, $M\ge5$, $n$ outside $m,2m,4m$, a missing witness and odd old valuation at $q$. In [odd-list notation](odd-triangle.md), write $X=m-2K-2$, $Y=M-2\lfloor K/q\rfloor-2$, $Z=M-2D-2$, $D=\min(K\bmod M,M-1-(K\bmod M))$.

Fix $\varepsilon,\eta>0$ and a bound on the number of distinct prime factors of $m$. For sufficiently large $m$ the following conditions cannot hold together, for $r=1$ or $2$.
$$
 X\le m^{1-\varepsilon},\qquad |Z/M-r/3|\le m^{-\eta}.
$$
The earlier [composite argument](filtered-descent.md) required every factor of $M$ to grow at least as a fixed power of $m$. Here **all small factors are allowed**, even three. This excludes two more fixed centers in the setting of [the midpoint argument](odd-triangle.md).

The obstacle is simple. To distinguish thirds, our best multipliers are 6 and 12. When three divides $M$ we cannot plug either multiplier into the mixed identity. Instead we sum the two unit lifts from the smaller modulus. Both give zero upstairs. Downstairs the omitted multiples of three give precisely the desired term.

![Two unit lifts remain after deleting the multiple of three](projected-thirds.svg)

## 1. The finite identities

Work along a hypothetical unbounded sequence. Decrease $\varepsilon,\eta$ to below $1/4$ if needed. By [the endpoint estimates](lower-overlap.md#4-a-uniform-consequence-at-both-ends), $X\ge q>M$, $M\ge m^\varepsilon$, and $1\le Y\le X/q$. Put $N=\lfloor m^{\min(\varepsilon,\eta)/4}\rfloor$. Take odd $t\in[N,2N]$ with $t-6,t,t+6,t+12$ all coprime to $3m$. All arguments below have size $O(N)$, so their products with $X$ are $o(m)$ and $NY/M+N|Z/M-r/3|=o(1)$.

For a denominator $b$ prime to $M$, let
$$
 F_b(a)=\sum_{1\le y\le Y,\ (y,2M)=1}[|k|_{2b}<br/3]\pmod2,
 \qquad k\equiv (b-ay)/M\pmod{2b}.
$$
Use modular division and distance to a multiple of the subscript. For ordinary unit pairs this is the [mixed count](odd-triangle.md#1-the-exact-test) because the exact comparison uses $|k+ay/M|_{2b}\le bZ/M$. There is no tie at any moving denominator since none is divisible by three. At a fixed denominator 6 or 12 and odd numerator, $k$ is odd while $br/3$ is even. Folding $a$ modulo $2b$ up to sign leaves $F_b(a)$ unchanged.

For distinct unit arguments of opposite parity used here,
$F_b(a)=F_a(b)$ since the top products cannot be equal. For the odd pairs below the gcd is one and
$$
 F_b(a)+F_a(b)=P(\max(a,b)),\qquad
 P(s)=\#\{1\le j\le X/s:(j,2m)=1\}\pmod2.
$$
These are the [mixed comparisons](cross-gaps.md#1-replace-squares-by-mixed-terms) after complementation. The top products are too small to wrap.

We reduce both cases to $F_b(c)$ with $c=6$ or $12$ and odd $b$ one of the four moving arguments.

* **Two thirds.** Sum the three edges on $t,t+6,t+12$. Upstairs only $P(t+6)$ survives. At the middle vertex the two lower terms coincide by folding. At either end $b$, for each $y$, put $k_0\equiv-6y/M\bmod 2b$. The two residues are $k_0,2k_0$ up to sign. The two bits differ exactly when $|k_0|_{2b}>b/3$, by splitting the interval at $b/3,2b/3$. This is the bit for $F_b(6)$ since its residue is $b+k_0$. Thus $P(t+6)=F_t(6)+F_{t+12}(6)$.
* **One third.** Use the edge $t,t+6$. At each end $b$, let $v=b\pm6$ be the neighbor. The two residues at denominator $2b$ for numerators $v,v+2b$ are both lifts of $b+k_0$ modulo $2b$, where now $k_0\equiv (b-vy)/M\bmod 2b$. They differ by $2b$ since $y$ is odd. Their bits sum to $[|k_0|_{2b}>b/3]$. Therefore $F_b(v)$ is the list length plus $F_{2b}(v)+F_{2b}(v+2b)$. Fold the second numerator to $b\mp6$, swap at each unit pair and fold $2b$ to 12. The two list lengths cancel. Hence
$$
                 P(t+6)=\sum_{b=t-6,t,t+6,t+12} F_b(12).
$$

## 2. Recover the terminal terms

If $3\nmid M$, swap to $F_c(b)$, constant on progressions modulo $2c$. Suppose instead $M=3U$. Restrict to $c=6,12$ and moving $b$ as above. Since $m$ is squarefree, the ratio $c/b$ modulo $Uq$ has two unit lifts modulo $m$. Neither is $\pm1$ modulo $M$ since $U\gg N$. For either lift the upper overlap is zero. Any hit would give $cx\equiv\pm b x'\bmod Uq$ with odd $x,x'\le X$. No wrap and parity forbid this.

Sum the mixed identities for these lifts. At each $y$ the forward terms count positive odd $z\le Z$ prime to $M$ with $bz\equiv\pm cy\bmod U$. Indeed precisely one of the signs fits, and for each such $z$ exactly one lift fits modulo three. The reverse terms count the same test with $b,c$ interchanged. These two counts have equal total parity.

In each orientation first count all odd $z$ satisfying the congruence, then subtract those divisible by three. Coprimality with $U$ is automatic. In the forward direction the deletion $z=3w$ gives the exact test
$$
              |k+(c/3)y/U|_{2b}\le bZ/(3U),\qquad
              k\equiv(b-(c/3)y)/U\bmod 2b .
$$
Indeed $Z/3<U$, so there is at most one positive odd representative up to sign. This is **precisely** $F_b(c)$ because $3\nmid b$ and $b/U\equiv b/M\equiv b\bmod 2b$ in modular division.

In the reverse direction, count both the full and deleted lists by signed representatives. An equation $az\equiv\pm by\bmod U$ for positive odd $z\le R$ is counted by integers
$$
 k\equiv (a-by)/U\bmod 2a,\qquad |k+by/U|\le aR/U .
$$
Here $(a,R)=(c,Z)$ or $(3c,Z/3)$. Both thresholds approach $cr$, even, and $k$ is odd. Thus these counts depend on $b$ only modulo $6c$.

For the full forward count instead use
$$
 k\equiv (b-cy)/U\bmod 2b,\qquad |k+cy/U|\le bZ/U .
$$
Replacing the test by $|k|<br$ is exact except at $k=\pm br$. Equality is impossible for $r=2$ by parity. For $r=1$ both endpoints occur exactly when $b\mid y$, since $(c,b)=1$. Compared with a baseline of $r$ points per $y$ (an interval of length $2br$), the count changes only there. Write $y=bj$. The two endpoints are accepted respectively when $cj\le Z-U$ and $-cj\le Z-U$. Thus the correction uses just the counts of positive $j$ coprime to $2M$ through $Y/b$, cut by a bound independent of $b$.

## 3. Separate the last varying count

Pass to a subsequence fixing the bounded prime factors. Restrict $t$ to a fixed progression modulo 72 and all bounded primes with $t\equiv1\bmod 3$, $t$ odd and $t\equiv-3$ at every bounded prime at least five. These prescriptions are compatible by choosing the remaining residues modulo 72 accordingly. The four moving arguments avoid all bounded primes. Removing those that meet a growing prime costs $o(N)$ points since there are boundedly many primes.

All terminal counts are now constant apart from the corrections through $Y/b$. By inclusion-exclusion over growing factors, the right side is a finite sum of periodic count parities with arguments $Y/(db)$ for $d\mid M$, and constants. A cutoff by a fixed bound changes branch at most once, so pass to a subsequence and restrict $t/N$ to an open subinterval avoiding all limiting changes. On the left, $P(t+6)$ has leading periodic count through $X/(t+6)$ with the fixed prime filter. Its deletion terms have numerators $X/d$ for growing $d$ and therefore $o(X)$, as does $Y$.

The [reciprocal argument](rational-lifts.md#4-the-largest-reciprocal-phase-cannot-cancel) now gives a contradiction. The leading coordinate is uniform on a fixed common period and independent of the other growing coordinates, since $X/N$ grows to infinity at most as a fixed power of $N$ and every other numerator is $o(X)$. Bounded coordinates are fixed away from jumps on a smaller subinterval. The leading count takes both parities because 1 is a unit. It cannot agree identically with the remaining sum.

The [audit](audit_projected_thirds.py) checks the endpoint identities and the projection with exact integer counts, independent of a purported Lucas failure. The asymptotic argument is a paper proof for review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.

## 4. A fixed finite set of forbidden primes for every fixed center

There is a second extension under the same hypotheses except that the target $r/3$ is replaced by **any fixed reduced fraction** $\beta=r/d\in(0,1)$. We now require every prime of $M$ to exceed a constant depending on $d$. They may remain fixed as $m$ grows.

We give an explicit, though wasteful, choice. Write $d=2^h f$ with $f$ odd. If $f>1$, choose $H=2^j$ with $j\ge1$ minimal such that $H\equiv\pm1\bmod f$. Otherwise put $H=1$. Set $L_*=2^h H$. It suffices that every prime of $M$ exceed
$$
                    100(d+L_*)^3.
$$

Take the step $g=2d$, odd $t\equiv1\bmod 2d$, and use the following edges. The top sum is one edge from $t$ to $t+g$ in the odd case. In the even case add the $H$ adjacent edges on $t,t+g,\ldots,t+Hg$ and the long edge connecting the extremes. Since each length is a power of two times $d$, the endpoints of each edge are coprime. The resulting sum upstairs is respectively
$$
                   P(t+g),\qquad \sum_{i=1}^{H-1}P(t+ig).
$$

Downstairs the interior vertices cancel in the even case. At either extreme $b$, use $z=k_0/b$, $k_0\equiv\pm gy/M\bmod 2b$ and $G_c(z)=[|z|_2<c]$. The odd case calls for $G_\beta(z)$. The even case calls for $G_\beta(z)+G_\beta(Hz)$. In every case the true thresholds may be replaced by strict rational ones here since $d$ is fixed and $b\equiv1\bmod d$.

Apply [the dyadic lift](rational-lifts.md#2-turn-odd-pairs-into-opposite-pairs) with $M$ in place of $p$, retaining the unit filter. For odd $r$ use the indicated sequence of lifts, with $g$ in place of 2 for the displacement. The congruence $H\equiv-1$ works as well as $+1$ because the distance is unsigned. For even $r$, $d$ is odd and $|H\beta|_2=\beta$. Iterating equation (3) there $j$ times telescopes to
$$
 G_\beta(z)+G_\beta(Hz)=
 \sum_{i=0}^{j-1}\left(1+G_{1-|2^i\beta|_2}(2^i z)\right) \pmod2 .
$$
Each summand is exactly the lift at $L=\lambda=2^i$. No endpoint occurs in these identities since the odd part $f>1$ of the denominator is prime to $b$ or, for pure powers of two, the lift stops before $d\mid L$.

All opposite-parity tests now undergo [the same Euclidean folds](rational-lifts.md#3-track-boundary-errors-instead-of-discarding-them). For clarity, each pair starts with denominator $Lb$ and numerator $(2a+1)b\pm\lambda g$ for $0\le a<L$, or $\lambda g$ at $L=1$. The arguments are coprime and the slope determinant has magnitude $L\lambda g$. With opposite slope parities, repeated folds after ordering reduce their sum by at least one per fold until one slope vanishes. The remaining slope is one and the constant entry is $L\lambda g$. Put the latter in the denominator and fix the final numerator residue modulo twice that constant. In particular, no terminal modulus introduces a prime larger than $d$.

Here is why we can impose the unit restrictions simultaneously. There are fewer than $4L_*$ initial pairs across both ends by summing the sizes of the dyadic lifts. Each starts with slope sum at most $3L_*$ and generates at most $3L_*+2$ affine entries. Every nonconstant entry has slope at most $3L_*$. At every bounded prime dividing $M$ each excludes at most one residue, and the stated bound exceeds the total number of entries including the vertices. Use the Chinese remainder theorem for these bounded primes along with the fixed progression needed above, whose prime factors are at most $d$. Growing primes cost $o(N)$ choices. As usual pass to subsequences first to fix the bounded primes.

The boundary terms from the folds are treated exactly as in [the fixed rational proof](rational-lifts.md#3-track-boundary-errors-instead-of-discarding-them). The substitution $y=bn/d$ when $d\mid b$ keeps the filter $(n,M)=1$, as all denominators are units and $d$ is prime to $M$. Incorporate bounded primes in a fixed common period and expand only over growing prime factors. After restriction to a subinterval, all nonconstant correction phases have the form $U/(At+B)$ with $U=O_d(Y+|dZ-rM|)=o(X)$, $A>0$ and fixed $A,B$.

We finish by checking that the several top counts cannot cancel one another. Write $l=1$ in the odd case and $l=H-1$ in the even case. Take $N=\lfloor m^\tau\rfloor$ with $0<\tau<\min(\varepsilon,\eta,1/(4l))$. Each upper count has main coordinate $X/(t+ig)$ and deletion coordinates $X/(a(t+ig))$ for growing $a$. They share a common period with the corrections after fixing bounded prime factors. As in §3, discard bounded-scale coordinates by restricting to a subinterval away from jumps.

In any fixed integer Fourier combination involving a nonzero main frequency, put $z=t/N$ and expand all fractions to order $l$ to obtain
$$
            \sum_{k=1}^{l} c_k z^{-k}+O(X/N^{l+1}).
$$
The estimate holds also for each fixed derivative. If the main frequencies are $u_i$, then $c_kN^k/X=\sum_i u_i(-ig)^{k-1}+o(1)$ up to a common period factor, since all other numerators are $o(X)$. The Vandermonde matrix is invertible, so $T=\max_k|c_k|\gg X/N^l\to\infty$. Divide by $T$ and pass to a subsequence. The phase converges with derivatives to a nonzero polynomial in $1/z$ without constant term. [The shifted differencing argument](three-inversions.md#4-the-last-phase-cannot-be-cancelled) applies because $T$ is at most polynomial in $N$. Thus the main coordinates are jointly uniform and independent of the other growing coordinates. Those have uniform individual marginals by the ordinary reciprocal estimate. The discontinuities have measure zero. Each main count takes both parities with positive probability, a contradiction.

The bound on prime factors is independent of the index, but depends strongly on the chosen rational center. The projection in §§1–3 removes that dependence for thirds. No uniform conclusion over varying denominators follows from this section.

[ProjectedThirds.lean](ProjectedThirds.lean) verifies uniqueness of the lift at three, the deletion congruence and inequality, the folded one-third test, and the signed endpoints. Section 4 is a separate paper argument.
