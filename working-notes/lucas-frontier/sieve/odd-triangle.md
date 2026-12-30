# One half upstairs excludes one quarter downstairs

**Proof draft for independent review.** Assume the [returning-prime hypotheses](lower-overlap.md), with odd radical $m=Mq$, $M\ge5$ and $E=1$. Let $K$ be the folded cutoff, $D=\min(K\bmod M,M-1-(K\bmod M))$ and $J=\lfloor K/q\rfloor$ as there. Write
$$
 X=m-2K-2,\qquad Y=M-2J-2,\qquad Z=M-2D-2.
$$
These are the ends of the three lists of omitted positions after conversion to odd representatives.

Fix $\varepsilon,\eta>0$ and a bound on the number of prime factors of $m$. For sufficiently large $m$, failure cannot satisfy both
$$
 X\le m^{1-\varepsilon},\qquad |2Z-M|\le M m^{-\eta}.             \tag{1}
$$
The second condition places $D$ near $M/4$. This adds an interior exclusion to the earlier [simultaneous endpoint test](lower-overlap.md#5-simultaneous-separation-of-two-endpoints). Section 3 gives a narrower exclusion with no bound on support size. The general half endpoint with $D$ arbitrary is still open.

The [triangle near zero](cross-gaps.md) makes two lower counts equal. Near one half we can make them **complementary** instead. Choose the short vertex to be four. With two in its place an exact tie can occur.

![Odd representatives at vertices 4, 5 and 9](odd-triangle.svg)

## 1. The exact test

Take $t\ge5$ odd and $s=t+4$, both coprime to $m$. Suppose $Y\ge1$ and
$$
    2s<M,\qquad 2sX<m,\qquad s(2Y+|2Z-M|)<M .                 \tag{2}
$$
Then
$$
 \#\{j\le X/s:j\ge1,(j,2m)=1\}
  =\#\{y\le Y:y\ge1,(y,2M)=1\}\pmod2.                     \tag{3}
$$

Use the [mixed overlap identity](cross-gaps.md#1-replace-squares-by-mixed-terms) at each ratio of distinct vertices from $\{4,t,s\}$. These ratios are outside $\pm1$ modulo $M$ by (2). Complement both smaller prefixes. This leaves the sum of the two mixed overlaps unchanged modulo two, since the two copies of each weight and the full group size cancel. Complementing the upper prefix preserves its autocorrelation since $\varphi(m)/2$ is even. On a circle of odd modulus $d$ multiply each omitted representative $x$ by $-2$ and take the positive odd representative $d-2x$. It is the unique odd representative between 1 and $d-1$ up to sign. Thus we have unit lists of odd numbers through $X,Y,Z$ respectively.

At vertex $b$, the other vertices are $a,c$. For each odd unit $y\le Y$ choose
$$
 k\equiv(b-ay)M^{-1}\pmod{2b}.
$$
Then $(ay+kM)/b$ is an odd representative of $ay/b$ modulo $M$. Its magnitude up to sign and translation by $2M$ is at most $Z$ exactly when
$$
             |k+ay/M|_{2b}\le bZ/M ,
$$
where the left side denotes distance to $2b\mathbb Z$. By (2),
$$
   ay/M + |bZ/M-b/2| < 1/2.
$$
For odd $b$, the integer $|k|_{2b}$ is separated from $b/2$ by at least $1/2$. For $b=4$ the integer $k$ is odd, so it cannot tie at 2. Thus the test is exactly $|k|_{2b}<b/2$.

At each vertex, $c\equiv\pm a+b\bmod 2b$ since $s=t+4$. Replacing $a$ by $c$ therefore replaces $k$ by $\pm k+b$ modulo $2b$ since $y$ and $M$ are odd. The two distances sum to $b$. Exactly one of the two mixed terms at this vertex counts $y$. Summing over all three vertices gives the right side of (3).

Upstairs, any hit between positive odd representatives $x,y\le X$ forces $ax=by$ by (2). The two edges incident to 4 have no hits by parity. The edge $s/t$ has exactly the count on the left of (3) since $s,t$ are coprime. This proves the test.

## 2. Moving the odd vertex

Suppose (1) holds for arbitrarily large $m$. The constant-prefix cases are impossible by the [inertia law](inertia-overlap.md). By [the earlier endpoint estimate](lower-overlap.md#4-a-uniform-consequence-at-both-ends), we have $X\ge q>\sqrt m$ eventually and hence $M\ge m^\varepsilon$. Also $1\le Y\le (X+1)/q$ by division into $q$-blocks.

Take $N=\lfloor m^{\min(\varepsilon,\eta)/2}\rfloor$ and $N\le s\le2N$. All the size conditions in (2) hold eventually. Pass to a subsequence fixing the bounded prime factors of $m$. Take $s\equiv 2$ modulo each such odd prime and $s$ odd. This ensures that $s,s-4$ avoid the bounded factors. Avoiding the growing factors costs $o(N)$ choices since their number is bounded.

Now $X/N\to\infty$ and $X/N$ is bounded by a fixed power of $N$. The [reciprocal-phase argument](power-gap.md#the-coprimality-filter) with filter $2m$ and this fixed progression realizes both parities of the left side of (3) with positive limiting proportions after a further subsequence. Indeed the arguments with growing denominators in the inclusion-exclusion sum are of smaller scale than $X/s$, and the leading periodic count of units for the bounded factors takes both parities. The right side is fixed for each $m$. This contradicts (3).

## 3. Unbounded support

For arbitrary numbers of prime factors, $X>0$ and any fixed $0<\varepsilon<1/12$, a failure at sufficiently large $m$ cannot have both
$$
 X\le m^{2/3-\varepsilon},\qquad
 |2Z-M|\le M m^{-\varepsilon}/\sqrt X .
$$
Indeed the same endpoint estimate gives $X\ge q$, using loss $\varepsilon/2$ there. Take $N=\lfloor\sqrt X m^{\varepsilon/4}\rfloor$. Then $NX/m$, $N/M$ and $N|2Z-M|/M$ all tend to zero, since $M=m/q\ge m/X$. Thus (2) holds for all $N\le s\le 2N$ with $t=s-4$.

Choose $j$ coprime to $2m$ in $[0.6X/N,0.8X/N]$, possible by inclusion-exclusion since the interval length grows as a positive power of $m$ and $3^{\omega(m)}=m^{o(1)}$. On the two adjacent intervals where $\lfloor X/s\rfloor$ is $j$ and $j-1$, the left side of (3) differs by one. Each interval lies inside $[N,2N]$ for large $m$ and has length comparable to $N^2/X$, again a positive power of $m$. It contains an odd $s$ with both $s,s-4$ units. Indeed each odd prime dividing $m$ excludes two residues and inclusion-exclusion gives density at least $3^{-\omega(m)}/2$ with error at most $2\cdot3^{\omega(m)}$. Equation (3) cannot hold on both intervals.

The [audit](audit_odd_triangle.py) tests 427 eligible triangles by direct counts, including both signs of $q\bmod M$, composite $M$ and every combination of lower and upper parity. These samples test the identities in isolation. Unequal parities rule out the corresponding cutoffs under the arithmetic hypotheses. Run with Python 3 and SymPy. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and verification.

[OddDescent.lean](OddDescent.lean) checks the complementary inequality and the parity obstruction to hits on the other two edges. To see the role of the quarter hypothesis, take $M=101,q=607,K=29754,t=5$. Then $X=1797,Y=1,Z=19$. The two odd representatives at each vertex are respectively $77,23$ at 4, $21,79$ at 5, and $79,23$ at 9. None is at most 19. Thus the complementary count fails without the proximity assumption. This example concerns the geometry alone.
