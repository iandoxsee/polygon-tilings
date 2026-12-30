# One sparse row can distinguish all pairs of cutoffs

**Proof draft.** A relation on small multipliers gives a test of an interval at several different scales. The fastest scale contributes many copies of a boundary. If its multiplier is coprime to the others, each slower scale can obscure at most four copies. One surviving boundary is enough.

At $N=1537$ the circular sign space contains no pair among the first thirteen positions. It does contain the sum of positions $1,4,9,13$. The thirteen copies of one boundary outnumber the twelve possible obstructions from the other three multipliers. A small dimension bound handles the short intervals left over.

![Thirteen copies of one endpoint tested against three other scales.](isolated-jump.svg)

## 1. Statements

Use the [sign comparison](sign-recovery.md#1-separate-the-two-uses-of-unit-signs) at a squarefree composite $N>30$ prime to six. Put $q=\max\{p:p\mid N\}$, $M=N/q$, $G=(\mathbb Z/N)^\times/\{\pm1\}$ and $d=|G|$. Write $R$ for the binary span of the circular sign rows there, including the all-ones row. Its deficiency is $k=d-\dim R$. It is stable under multiplication of the indices by $G$, by the circular unit identity $E_{uv}=E_u\sigma_u E_v$ and reduction of odd subscripts up to sign. Only this translation stability is needed in the combinatorial argument, so $R$ can equally well be an arbitrary translation-invariant binary subspace. Let $J$ be an upper bound for the gap between consecutive integers coprime to $N$ on the whole line.

Use all $h\in G$ unless $M\mid q-1$ or $M\mid q+1$, when we use the subgroup of elements reducing to $\pm1$ modulo $M$. Call this second choice the restricted case. Two cutoffs agree in the comparison when the indicator $F$ of their gap satisfies
$$
                 F(x)+F(hx)\ \perp\ R
                 \qquad\text{for every allowed }h.
$$
We identify the empty and full prefixes.

Suppose a nonempty set $A$ of positive integers prime to $N$, of maximum $B$, satisfies
$$
 \sum_{a\in A} e_a\in R,\qquad
 B>4(|A|-1),\qquad \gcd(B,a)=1\quad(a\in A,\ a<B).
$$
Here $e_a$ means the coordinate vector at folded residue $a$. Assume
$$
                 N>2B^2J
$$
and strengthen this to $N>8B^2J$ in the restricted case.

**Separation theorem.** Each of the following additional assumptions suffices for the stated conclusion.

| Additional assumption | Conclusion |
|---|---|
| $d>2k(BJ+1)$ | All cutoff cells are distinguished. |
| $N>12B^2J$ | Each of the three reference cutoffs $0,N/6,N/3$ is distinguished from every other cell. |
| $N>4B^3J$ | All cutoff cells are distinguished. |

The second row already gives the [sign recovery for Lucas sequences](sign-recovery.md#1-separate-the-two-uses-of-unit-signs) for every admissible pair with $Q\not\equiv2\bmod4$. A missing witness then forces constant signs after adjustment, for either root type. This need not force the adjusted ratios to be squares.

**Consequence for arbitrary numbers of prime factors.** Fix $\varepsilon>0$. In **both** cases every pair separates for sufficiently large $N$ if
$$
                           k\le N^{1/2-\varepsilon}.
$$
Indeed $J=N^{o(1)}$ is available by inclusion-exclusion, since an interval of length $L$ contains $L\varphi(N)/N+O(2^{\omega(N)})$ units, and $2^{\omega(N)},N/\varphi(N)=N^{o(1)}$. We may assume $0<\varepsilon<1/2$. By the prime number theorem there are at least $k+1$ primes not dividing $N$ in $(N^{1/2-\varepsilon/2}/2,N^{1/2-\varepsilon/2}]$. Their coordinate vectors are dependent modulo $R$. A nonempty dependence supplies $A$, with $B>4k$ and all the first row's inequalities for sufficiently large $N$. This is a sufficient rank condition. We have no general bound of this strength on $k$.

**Unconditional rank consequence.** For every nonconstant indicator $F$ of a single interval on the folded units, put
$$
 W_F=\operatorname{span}_{\mathbb F_2}
       \big\{x\longmapsto F(tx)+F(htx): t\in G,\ h\text{ allowed}\big\}.
$$
Then $\dim W_F>N^{1/2-\varepsilon}$ for every sufficiently large $N$, uniformly over the interval. This includes the restricted case with only inertia differences. Indeed take $R=W_F^\perp$, a stable space of deficiency $\dim W_F$. By construction the two ends of the interval agree in its comparison. A smaller or equal deficiency would contradict the preceding consequence. The [earlier square-root rank estimate](rank-cover.md) treated a fixed number of intervals on a prime field. Here the interval is single, and the rank is taken directly on the composite modulus with any number of prime factors. No projection to one prime is required.

## 2. Isolating one jump

Assume two distinct cells agree. Write $F(x)$ as the indicator of $l<|x|_N<u$, where $|x|_N$ is the distance to $N\mathbb Z$. Take $0\le l<u\le N/2$ avoiding the unit representatives, retaining the exact reference endpoint when relevant. Both the gap and its complement contain units. The function
$$
                       D(x)=\sum_{a\in A} F(ax)\pmod2
$$
is constant on the unit positions. Indeed pairing the row and its translates with $F(x)+F(hx)$ shows $D(x)=D(hx)$. In the restricted case this initially gives constancy only on each fiber over $M$ modulo sign. The next argument connects the fibers.

**Across the fibers in the restricted case.** We have $N\le q(q+1)$ since $M\mid q\pm1$, and $J\ge3$ since CRT gives two consecutive nonunits. Thus $N>8B^2J$ forces $q>4B$. If $D$ were nonconstant on units, two consecutive unit integers $v<w$ at distance at most $J$ would have different values. Translate this pair by $jM$ for $0\le j<q$. At most two translates lose a unit to divisibility by $q$. The other $q-2$ or more still give different values, so some $F(ax)$ must change between the two ends of each.

Fix $a\in A$ and an endpoint among $\pm l,\pm u$. As $j$ varies the starting points $a(v+jM)$ form an equally spaced grid of step $M$ on the circle, since $a<q$. At most $1+aJ/M$ of them can meet the specified endpoint in moving forward by $a(w-v)$. Writing $s=|A|$ gives
$$
             q-2\le 4s+4sBJ/M < 4s+sq/(2B).
$$
This is impossible. For $s=1$ the original constancy on fibers already gives constancy of $F$ on fibers. A nonconstant gap has either it or its complement containing an open interval of length at least $N/6$. Every fiber meets such an interval, as shown below, since $q\ge7$. This contradicts nonconstancy. For $s\ge2$ we have $B\ge5$, $4s\le B+3\le8B/5$ and $q>4B$, making the last bound at most $3q/5$. This proves constancy of $D$. A one-term row would make $F$ constant in either case, so assume $B\ge5$ from now on.

For the fiber observation, any open interval in $(0,N/2)$ of length greater than $M$ meets every fiber. Both opposite residue classes modulo $M$ have representatives in it, and they cannot both be multiples of $q$ since their sum is a positive multiple of $M$ strictly below $N$.

**A jump that cannot cancel in either case.** Suppose $u-l>BJ$ and at least one of $l,N/2-u$ is greater than $BJ/2$. Take $c=l$ if the first is greater, otherwise $c=u$. On the circle of circumference $N$, $c$ is at distance greater than $BJ$ from every other endpoint among $\pm l,\pm u$. Thus each of the $B$ copies
$$
                       x_i=(c+iN)/B,\qquad 0\le i<B
$$
is an actual jump in $F(Bx)$ with no other boundary of that summand within distance $J$.

Fix $a\in A$ smaller than $B$ and one endpoint $c'\in\{\pm l,\pm u\}$. If any preimage under $a$ of $c'$ lies within distance $J$ of $x_i$, then for an integer $j$,
$$
             |ac-Bc'+(ai-Bj)N|\le aBJ.
$$
Since $2aBJ<N$, this determines at most one integer $ai-Bj$. Coprimality determines $i\bmod B$. Thus at most $4(|A|-1)$ copies have a competing boundary that close. At a remaining copy, the two nearest unit positions on the two sides are within distance $J$. The copy itself is not a unit position since $B$ is a unit and $c$ is not a unit position. Only the fastest summand changes. This contradicts constancy of $D$.

We may therefore choose $S$ to be either the gap of length at most $BJ$, or its complement consisting of two end pieces each of length at most $BJ/2$. Its unit indicator $f$ is nonconstant, has at most $BJ+1$ selected positions on the folded half and still gives a constant sum $\sum f(ax)$. The count for two pieces uses that the one at zero excludes zero.

## 3. Short intervals

**Dimension argument.** Some allowed $h$ changes $f$. This is immediate with all multipliers. In the restricted case the complement of the short set contains an open interval of length at least $(N/2-BJ)/2$ which exceeds $N/q$ since $B\ge5$, $q>4B$ and $N>8B^2J$. Every fiber meets the complement, and a fiber meeting $S$ cannot be constant.

The nonzero vector $f(x)+f(hx)$ belongs to $R^\perp$ and has weight at most $2(BJ+1)$. Its translates remain in that space and cover all coordinates by transitivity. A basis selected from the translates must still cover every coordinate. Thus $d\le2k(BJ+1)$, proving the first row.

**Without a dimension estimate.** Under either of the other bounds the constant sum $\sum f(ax)$ must be zero. On the circle the union of the selected arcs has total length at most $2|A|BJ$ after summing over the multipliers. It has at most $2\sum a$ components, counting the two end pieces as arcs about zero and $N/2$ before taking preimages. If every unit lay in this union, the complementary arcs would have length at most $J$, giving $N\le 2|A|BJ+2J\sum a\le4B^2J$. Including or removing the two central points does not affect unit samples.

For any selected folded unit $y$, evaluate at $x=B^{-1}y\bmod N$. A second term must hit, so there exist $a<B$ in $A$ and a selected $z$ with
$$
                           ay\equiv\pm Bz\bmod N. \tag{1}
$$
Suppose a common integer $t$ gives $0<|ty|_N<N/(2B)$ for every selected $y$. Choose $y$ minimizing this distance and use (1). Multiplying by $t$ and taking distances gives $a|ty|_N=B|tz|_N$ without wraparound. This contradicts minimality.

For a reference endpoint use its denominator $t=1,6,3$ on a short gap, or $t=2$ on the two end pieces. Then $|ty|_N\le6BJ$ and the second bound suffices.

For an arbitrary short gap choose one instance of (1), and put $t=a\mp B$ with matching signs. It is nonzero of magnitude less than $2B<N$. For any other selected $y'$,
$$
              |ty'|_N\le a|y'-y|+B|y'-z|\le 2B^2J.
$$
This uses the small diameter of the gap and (1). Thus the third bound suffices, again using $t=2$ for the two end pieces.

## 4. Checks

| $N$ | $d$ | $k$ | $J$ | Row positions | $2k(BJ+1)$ |
|---:|---:|---:|---:|---|---:|
| 1537 | 728 | 9 | 3 | 1, 4, 9, 13 | 720 |
| 2059 | 980 | 5 | 3 | 1, 8, 10, 13 | 400 |
| 2117 | 1008 | 7 | 3 | 4, 7, 13, 15 | 644 |

The [audit](audit_isolated_jump.py) verifies the rows and bounds, checks for two-position relations up to $B$, and distinguishes all prefixes directly with translates of just the selected row. The first two examples have no such pair. The third also has the pair 14 and 15. For a restricted example, at $895=5\cdot179$ we have $k=2$, $J=3$, $d=356$ and use positions $1,6$. Here $8B^2J=864$ and the prefix labels remain distinct after quotienting by vectors constant on each fiber modulo five up to sign. Run `python3 audit_isolated_jump.py` with SymPy. These examples illustrate a sufficient test. The consecutive range is unchanged. This draft has no Lean verification or priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, checks and writing.
