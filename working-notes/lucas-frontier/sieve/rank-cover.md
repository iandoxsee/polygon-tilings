# A square-root bound for the rank of interval sums

**Proof draft.** Let $q$ be prime. Take a function $F:\mathbb F_q\to\mathbb F_2$ equal to a constant plus at most $m$ indicators of cyclic intervals
$$
 b+a\{0,\ldots,l-1\},\qquad a\ne0,\quad 0\le l\le q .
$$
Write $R(F)$ for the binary rank of the rows $(F(ix))_{x\in\mathbb F_q^\times}$ with $i\in\mathbb F_q^\times$. For each fixed $m$, if $F$ is nonconstant on the nonzero residues, then
$$
                      R(F)\gg_m \sqrt q .
$$

The intervals may have unrelated steps. This removes the logarithmic loss in [the earlier bound](interval-rank.md), including its consequences for single and multiple periods. For example, the two-interval obstruction of that note now requires a deficiency $\gg\sqrt q$ even after removing any one period of index at least $64$ in the full unit group. No corresponding upper bound for every prime is proved here.

The main simplification is that rows can overlap heavily. It is enough for their **union** to cover many positions. Indeed a basis must cover the same union. Small additive differences keep individual rows short, and a count of short integer directions makes the union large.

![A family of individually short rows must use many coordinates in total.](rank-cover.svg)

## 1. How many rows can hit one point?

For $q\ge256$ set $B=\lfloor\sqrt q/8\rfloor$ and use all integers $B<i\le2B$. Fix a residue $e$. For each $x$ let
$$
    n(x)=\#\{i:B<i\le2B,\ |ix-e|_q\le 2B\},
$$
where the bars give the magnitude of a least absolute residue. We claim
$$
      \#\{x:n(x)\ge t\}\le\frac{9B^2}{(t-1)^2},\qquad t\ge2. \tag{1}
$$

Represent each hit by a point $(i,w)$ with $w\equiv ix-e\bmod q$ and $|w|\le2B$. The points for a fixed $x$ lie on an ordinary rational line. Indeed the determinant of two differences is a multiple of $q$ and has magnitude at most $8B^2<q$. If at least $t$ points occur, let $(d,r)$ be the primitive integer direction of this line with $d>0$. Successive points have spacing at least one copy of $(d,r)$, so
$$
    d\le B/(t-1),\qquad |r|\le4B/(t-1).
$$
Also $dx\equiv r\bmod q$ by taking a difference and cancelling a positive multiplier at most $B$. Thus each possible direction determines $x$. Counting the pairs gives (1), since $t\le B$ whenever hits occur. No primality of the multipliers or distribution result for primes is needed.

In particular for $L\ge2$,
$$
 \sum_{x:n(x)>L} n(x)
   = L\#\{x:n(x)>L\}+\sum_{t>L}\#\{x:n(x)\ge t\}
   \le 27B^2/L.
$$
We may therefore turn $\gg B^2$ incidences in a bounded number of such families into $\gg B^2$ distinct positions. Discard incidences of multiplicity above a sufficiently large constant in each family separately, then count the survivors. The conclusion allows arbitrary subsets of the incidences, and a different invertible affine coordinate in each family.

### At a change of a word

Suppose $f$ is a binary word on the cyclic grid with at most $A$ changes and runs of length at least $2B$ in both values. Put
$$
      W_i(y)=f(iy)+f(iy+i).
$$
For each $B<i\le2B$ this row has weight at least $i$. Unwrap at the beginning of a run of length at least $i$ in one value and continue through a run of length at least $i$ in the opposite value. Each progression modulo $i$ meets both runs, hence has a change along it. Its starting point lies within this one turn of the circle. These $i$ starting points are distinct, and multiplication by $i$ permutes the grid.

Each nonzero position also satisfies $|iy-e|_q\le2B$ for some change $e$ of the word, since the segment from $iy$ to $iy+i$ must contain such a change. By (1), the union of the supports has size $\gg_A B^2\gg_A q$. The same argument works for any positive proportion of the multipliers in this range.

## 2. Separating directions with explicit constants

For clarity here is a quantitative form, with deliberately loose constants. For $m\ge1$ set
$$
 A_1=2,\qquad A_{j+1}=1024m\,4^m A_j^4,\qquad
 C_j=2^m A_j,\qquad K_j=4C_j .
$$
We prove
$$
     R(F)\ \ge\ \frac{\sqrt q}{2^{17}m A_m^2 C_m K_m^m}. \tag{2}
$$
In particular $R(F)\ge q^{1/2-o(1)}$ even if $m$ grows with $q$, provided $m^2 4^m=o(\log q)$. Indeed the recurrence gives $\log A_m=O(m4^m)$.

Call the height of a nonzero residue the least $\max(|u|,|v|)$ for a representation $u/v$ modulo $q$ with integers $u,v$ prime to $q$. Start with one class per interval. At stage $j$, every class has a direction $a$ in which its word has at most $A=A_j$ changes, true initially since each interval has at most two changes. Put $C=C_j,K=K_j$ and
$$
                    L=128m A K C .
$$
If two classes have directions in ratio $u/v$ of height at most $L$, merge them using the common step given by multiplying the first by $v$ and the second by $u$. Moving $v$ steps in the first word changes at most $|v|A$ positions, by telescoping one position at a time. Similarly for the second. Their sum thus has at most $2LA=A_{j+1}$ changes in the common step. Increment $j$ and repeat. After at most $m-1$ mergers all remaining step ratios have height greater than the current $L$.

Use the final $A,C,K,L$ from now on. Up to a constant write $F=\sum_{j=1}^r F_j$ for the remaining $r\le m$ classes, with directions $a_j$. We may suppose $q\ge256$ and $B\ge16m A K C$, since otherwise (2) follows from $R(F)\ge1$ and $\sqrt q\le16B$ for $q\ge256$.

If every class has one value occupying at most $2AB$ positions, the entire word differs from a constant at at most $2mAB$ positions. After subtracting that constant the translates cover all nonzero positions by nonconstancy. A basis covers them too and has size at least $(q-1)/(2mAB)$. Restoring the constant costs at most one dimension. This proves (2) since $q-1\ge B^2$ and $R(F)+1\le2R(F)$. Otherwise choose a first class having more than $2AB$ positions of each value. Its word in direction $a_1$ has a run of each value of length at least $2B$, since it has at most $A$ changes.

## 3. Keeping the first class visible

Write $\Delta_a f(x)=f(x+a)+f(x)$ and
$$
        V_i=\Delta_{a_1}(F_1(i\,\cdot)).
$$
By §1 in the coordinate $x=a_1 y$, each support has size at least $B$ and lies in at most $A$ strings of length $i$ in direction $a_1/i$, one per change.

At least $B/2$ multipliers $B<i\le2B$ satisfy
$$
       |l i a_j/a_1|_q>4B\qquad(2\le j\le r,\ 1\le l\le K).
$$
Indeed fix $l,j$. All exceptions have representatives $w$ with $|w|\le4B$ and the same rational ratio $w/i$, since any cross-difference has magnitude at most $16B^2<q$ and is divisible by $q$. If the reduced denominator of this ratio is $d$, its numerator has magnitude at most $4d$. Thus the height of $a_j/a_1$ is at most $4Kd$, giving $d>L/(4K)$. Every exceptional $i$ is a multiple of $d$. Summing over the choices gives at most $8m K^2 B/L\le B/2$ exceptions.

For each retained $i$ we will apply an operator from the list
$$
      \mathcal D=\Delta_{a_1}\prod_{j=2}^r\Delta_{k_j a_j},\qquad 1\le k_j\le K.
$$
Choose the $k_j$ independently and uniformly for a moment. At any $x$ with $V_i(x)=1$, the first class contributes that one and some translated copies. For a given nonempty subset of the other directions, the probability its translate is nonzero at $x$ is at most $A/K$. To see this, fix all choices but one in the subset. For each of the $A$ covering strings at most one value of the remaining $k_j$ makes the translated point lie there, by the preceding separation inequality. The chance that any translated copy intervenes is therefore at most $2^m A/K=1/4$. By averaging we can fix an operator preserving at least three quarters of the original positions in the first class's contribution.

Every other class contributes at most $KC$ strings of length $i$ in its own direction $a_j/i$. Apply that class's own difference first, telescoping $k_j$ successive shifts, and then the other differences. Each string meets a first-class string in at most $1+2B/L$ positions. In fact the index pairs of common positions lie on a rational line since determinants of two differences vanish modulo $q$ and have magnitude at most $8B^2<q$. Distinct pairs are separated in maximum norm by at least the height of $a_j/a_1$. On a line, the coordinate of greater variation therefore gives the bound.

The other classes can remove at most $m A K C(1+2B/L)<B/4$ of the original positions. Hence at least $B/2$ positions in $\operatorname{supp}V_i$ remain visible in the actual output $\mathcal D(F(i\,\cdot))$.

## 4. Counting coordinates

There are at least $B^2/4$ visible incidences over all retained rows. Assign each to a change of the first word as in §1. In each of the at most $A$ families discard incidences at coordinates of multiplicity above $216A$. By (1) and its tail bound we lose at most $B^2/8$ incidences in total. At most $216A^2$ survivors share any one coordinate, so the union has at least $B^2/(1728A^2)$ positions.

Each output has weight at most $2m K C B$, by the same string bound for all classes. A basis covers the union, so the output rank is at least $B/(3456m A^2 K C)$. For each fixed operator its output rank is at most $R(F)+1$, allowing for the extra coordinate at zero. There are at most $K^{m-1}$ operators. Combining these bounds with $R(F)+1\le2R(F)$ and $\sqrt q\le16B$ gives (2).


## 5. Removing a growing list of periods

In the notation and hypotheses of the [sign lemma](interval-rank.md#1-an-arithmetic-consequence-with-short-periods-removed), suppose the two-interval word $Y$ is nonzero. For $t_1,\ldots,t_k$ dividing $(q-1)/2$ with
$$
       (q-1)/t_j\ge 2m_j4^{m_j},\qquad m_j=2^j,
$$
put $m=2^{k+1}$. Then
$$
  \deg G-\deg\gcd\left(G,\prod_{j=1}^k(T^{t_j}-1)\right)
     \ \ge\ \frac{\sqrt q}{2^{17}m A_m^2 C_m K_m^m}.
$$
Indeed the successive differences in that lemma leave a nonconstant word with at most $m$ intervals up to an additive constant. Its rank is at most the displayed difference of degrees by its annihilating polynomial. Applying (2) gives the result. The empty list is allowed. For example the bound is $q^{1/2-o(1)}$ if $2^k=o(\log\log q)$, uniformly over eligible lists. This gives a necessary condition only. The numerical constants are too small for ordinary size computations.

[Finite checks](audit_rank_cover.py) illustrate the covering argument and row supports. No end-to-end Lean verification or priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and checks.
