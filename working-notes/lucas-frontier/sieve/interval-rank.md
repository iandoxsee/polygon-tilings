# A rank bound for intervals in unrelated directions

**Proof draft for independent review.** The [covering argument](rank-cover.md) removes the logarithmic loss and makes the constants explicit. Section 1 below gives the link to the Lucas problem. By the [quarter reduction](sampled-quarter.md) the same sign lemma applies with any exponent on two in the index, for the coefficient class there.

Let $q$ be prime. A cyclic interval of step $a\ne0$ in $\mathbb F_q$ is a set of the form $b+a\{0,\ldots,l-1\}$ with $0\le l\le q$. Add indicators modulo two. For a function $F$ on $\mathbb F_q$ write $R(F)$ for the binary rank of the rows
$$
 (F(ix))_{x\in\mathbb F_q^\times},\qquad i\in\mathbb F_q^\times .
$$

**Interval lemma.** Fix $m$. If $F$ is a constant plus a sum of at most $m$ cyclic intervals, in arbitrary directions, and is nonconstant on the nonzero residues, then
$$
 R(F)\gg_m \frac{\sqrt q}{(\log q)^{3/2}}. \tag{1}
$$
The steps, lengths and starting points are all allowed to vary with $q$. The implicit constant can be very small. This is an asymptotic result.

The useful rows have prime multipliers near $B=\lfloor\sqrt{q/\log q}\rfloor$. A difference along an interval's own direction leaves short strings near its endpoints. We want a row to retain many such positions and to share few of them with other rows. The first problem calls for choosing the difference steps carefully. The second has a uniform answer even for directions we did not choose.

![Differences leave short strings. Positions unique to one selected row certify independence.](interval-rank.svg)

## 1. An arithmetic consequence with short periods removed

Here is a separate formulation for [the sign test](sparse-steps.md#2-the-period-from-a-single-prime). Let $q\ge7$ be prime, $h=(q-1)/2$, and $g$ a positive odd primitive root modulo $q$. With $y_i$ the least positive residue of $g^i$, put
$$
 B_g(T)=\sum_{i=0}^{h-1}\lfloor g y_i/q\rfloor T^i,\qquad
 G=\gcd(B_g,T^h-1)\quad\text{over }\mathbb F_2.
$$
For any $p\in\mathbb F_q^\times$, $E\in\mathbb F_2$, $0\le D,L\le h$, set
$$
 Y(x)=E+f_D(x)+f_L(x/p),\qquad f_j(x)=[x\in\{\pm1,\ldots,\pm j\}]
$$
on the nonzero residues. Suppose $Y$ is orthogonal to every multiplicative translate of the primitive-root signature, that is,
$$
 \sum_i [T^i]B_g(T)\,Y(g^{i+k})=0\qquad\text{for all }k .
$$

**Sign lemma.** Either $Y=0$, or
$$
 \deg G\gg \frac{\sqrt q}{(\log q)^{3/2}}.
$$
In the latter case the same lower bound holds for
$$
 \deg G-\deg\gcd(G,T^t-1)
 \qquad\text{for every } t\mid h \text{ with } (q-1)/t\ge64. \tag{2}
$$
In particular the rank obstruction survives the removal of all modes whose periods divide a common such $t$. The constants here are absolute. No Lucas hypotheses enter this lemma.

Indeed $B_g(1)=1$ since multiplying $g y_i=q\lfloor g y_i/q\rfloor+y_{i+1}$ out modulo two and summing telescopes from $y_0=1$ to $y_h=q-1$. Thus a constant $Y$ is zero. For the forward shift $T$ in the coordinate $x=g^i$, both $B_g$ and $T^h-1$ annihilate $Y$, hence so does $G$. Its shifts span dimension at most $\deg G$. Including the center of both intervals preserves their sum off zero. Apply (1) with $m=2$.

If $Y$ were invariant under $g^t$, [the sparse array lemma](sparse-steps.md#1-a-sparse-array-lemma) would make it constant on the nonzero residues. To recall the bounds, the two additive differences of steps $1,p$ are together convolution by a function supported on at most four positions. Applied to $Y$ they leave at most eight positions from the endpoints. Thus $2\cdot4\cdot8=64$ symmetries suffice. So $(T^t-1)Y$ is nonzero. It cannot be constant because $G(1)\ne0$. It is annihilated by $G/\gcd(G,T^t-1)$ and is a sum of at most four intervals off zero. Applying (1) with $m=4$ gives (2), including any repeated factors of $G$.

**Several periods.** For any fixed $k$ one can also replace the degree in (2) by
$$
 \deg G-\deg\gcd\left(G,\prod_{j=1}^k(T^{t_j}-1)\right)
$$
with the implicit constant now depending on $k$, provided $t_j\mid h$ and
$$
 (q-1)/t_j\ge 2m_j4^{m_j},\qquad m_j=2^j .
$$
Indeed before the $j$th difference there are at most $m_j$ intervals. The additive operator with one difference in each interval step has convolution support at most $2^{m_j}$, and leaves at most $m_j2^{m_j}$ endpoint positions in total. The sparse array lemma again prevents invariance. Each new difference is still annihilated by $G$, so cannot be a nonzero constant. Induct and apply (1) to the final sum of at most $2^{k+1}$ intervals. This permits different periods without bounding their least common multiple.

For nonzero coprime integers $P,Q$ with $Q\equiv2\bmod4$ and $U_{j+2}=PU_{j+1}-QU_j$, $U_0=0$, $U_1=1$, this gives a necessary condition for a failure at $n=p^a q^b$ or $2p^a q^b$ exceeding 30, with odd primes $p<q$ and any $a,b\ge1$. By [the two-interval reduction and conclusion](mixed_rigidity.md), together with the real, squarefree and small cases in [the sign test](sparse-steps.md), absence of a prime outside $P^2-4Q$ first dividing at $n$ to odd valuation requires the nonzero alternative above. This improves the exponent in the deficiency requirement from $1/6$ to arbitrarily close to $1/2$. We have no matching upper bound on the deficiency for arbitrary $q$.

## 2. How much two rows can share

Assume $q$ sufficiently large in terms of $m$. Let $\mathcal P$ be the primes in $(B,2B]$, of size $R\asymp B/\log B$ by the prime number theorem. We have $q/B^2\to\infty$. Fix two nonzero directions $a,b$. For each $i\in\mathcal P$ let $I_i,J_i$ be arbitrary progressions of lengths at most $i$ in steps $a/i,b/i$ respectively. We claim
$$
 \sum_{i,j\in\mathcal P,\ i\ne j}|I_i\cap J_j|
 \ll R^2+B+B^4/q\ll BR . \tag{3}
$$
The summation is over ordered pairs. In particular (3) allows $a=b$.

Index differences $r,s$ of two common points satisfy
$$
   a j r\equiv b i s\bmod q .
$$
Write $T_{ij}$ for the minimum of $\max(|r|,|s|)$ over nonzero integer solutions. All the actual differences are collinear over the rationals, since their pairwise determinants are divisible by $q$ and bounded by $8B^2<q$. Thus the intersection has size at most $1+2B/T_{ij}$ by spacing along a coordinate of maximal variation.

For $1\le D\le B/4$ there are at most
$$
 O(1+B^2D^2/q) \tag{4}
$$
ordered pairs with $T_{ij}\le D$. Indeed each gives a nonzero point $(jr,is)$ in the lattice $a x=b y\bmod q$, in the box of radius $U=2BD\le B^2/2$ for the maximum norm. Neither coordinate can vanish. Each point determines at most one ordered pair, since a coordinate of this size has at most one prime divisor exceeding $B$.

If the points of the lattice in this box span a plane, let $v$ be a shortest nonzero lattice vector, of norm $l$. Then $2Ul\ge q$ by taking a determinant with an independent point. There are at most $1+4Ul/q$ lines parallel to $v$ occupied by lattice points in the box, since the determinants with $v$ are multiples of $q$ of magnitude at most $2Ul$. Each line holds at most $1+2U/l$ points. The product is $O(U^2/q)$ as $l\le U$.

If instead they lie on a single line, write $(jr,is)=k(u,v)$ with $(u,v)$ the primitive integer direction. At least one of $j\mid u$ and $i\mid v$ holds, since otherwise $ij\mid k$, impossible by $|k|\le U$. Then $\max(|u|,|v|)>B$, so $|k|<B$ and both divisibilities hold. Thus only one prime pair is possible even if the line contains many points. This proves (4).

The pairs with $T_{ij}>B/4$ contribute $O(R^2)$. On dyadic ranges $D/2<T_{ij}\le D$ starting at $D=B/4$ and halving, the contributions are $O(B/D+B^3D/q)$ by (4). Summing proves (3). The argument here is why we chose prime multipliers.

## 3. Keeping many positions in each row

Write $\Delta_a W(x)=W(x+a)+W(x)$. Call the height of a nonzero residue $z$ the least $\max(|u|,|v|)$ for nonzero integers $u,v$ representing $z=u/v\bmod q$, with $q\nmid v$. Heights are submultiplicative and unchanged by inversion.

**Group the directions.** We can write $F$ up to a constant as $F_1+\cdots+F_r$, $r\le m$, and choose steps $a_j$ so that

* each word $t\mapsto F_j(a_j t)$ has at most $A$ changes on the cyclic grid,
* for $j\ne k$, the ratio $a_j/a_k$ has height greater than $L_0=100m K C^2$, where $C=2^m A$ and $K=C^2+1$.

All parameters are bounded in terms of $m$ alone. Here are details to avoid assuming a separation condition on the original steps. Starting at $H=2$, put $A=2mH^m$ and form $C,K,L_0$ as above. If any original step ratio has height in $(H,H^{2m}L_0]$, replace $H$ by the right endpoint and repeat. There are at most $m^2$ occupied ranges. At the first gap, ratios of height at most $H$ give an equivalence relation by submultiplicativity. In each class choose a representative step $a$ and express each step there as $a u/v$ with $|u|,|v|\le H$. Use $a_j=a\prod u$ over that class. Then $a_j$ is an integer multiple of each of its steps with multiplier of magnitude at most $H^m$. Translation by this amount in the interval coordinate changes at most $2H^m$ positions per interval. The ratios across classes still have height greater than $L_0$, as the adjustment costs at most $H^{2m}$.

If each word has one of its two values at fewer than $2A B$ positions, then $F$ differs from a constant in at most $2mAB$ positions. This difference is nonzero on the nonzero residues. Its multiplicative translates together cover all $q-1$ positions, hence so do any basis rows. Its rank is at least $(q-1)/(2mAB)$, and restoring the constant costs at most one dimension. This proves (1) in this case.

Otherwise relabel so that the first word has a constant block of length at least $2B$ in each value, by its change bound. Then
$$
 V_i(x)=\Delta_{a_1}(F_1(i\,\cdot))(x)
$$
has weight at least $i$ for each $i\in\mathcal P$. Indeed in the word coordinate this tests a shift by $i$. On an unwrapped stretch from one block to the next opposite block, each progression modulo $i$ meets both and must change value at least once. The starting positions of these changes are distinct modulo $q$ since we use at most one turn. The support of $V_i$ is contained in at most $A$ strings of length $i$ and step $a_1/i$, one per jump.

**Choose the other differences.** For all but $O_m(1)$ primes $i$ we have
$$
 |l i a_j/a_1|_q>4B\qquad(2\le j\le r,\ 1\le l\le K), \tag{5}
$$
where the bars mean least absolute residue in magnitude. For fixed $l,j$, two distinct exceptions $i,i'$ give $w,w'$ of absolute value at most $4B$ with $wi'=w'i$ modulo $q$. This is an integer equality for large $q$ since $16B^2<q$. Primality gives $w/i=w'/i'$ an integer of magnitude at most four, contradicting the height of $a_j/a_1$.

Apply the operator
$$
 \mathcal D=\Delta_{a_1}\prod_{j=2}^r\Delta_{k_j a_j},\qquad 1\le k_j\le K,
$$
to the row $F(i\,\cdot)$. For each $i$ satisfying (5) choose the $k_j$ successively so that the copies of $V_i$ do not overlap. Indeed the current support is covered by at most $C$ strings of length $i$ in step $a_1/i$. For a fixed ordered pair of strings, at most one $k_j$ can translate one to meet the other. Two choices would give a difference violating (5) since the index differences vary by less than $2i\le4B$. There are at most $C^2<K$ forbidden choices. Thus the first contribution retains at least $B$ positions.

Each other contribution is supported on at most $KC$ strings of length $i$ in its own step $a_j/i$. To see this, apply its own difference first and telescope the shift by $k_j i$ into $k_j$ shifts of size $i$, then double the number of strings for each remaining difference. An intersection of one such string with a first-direction string has at most $1+2B/L_0$ positions. Any two common positions have index differences representing the step ratio, so their first indices alone might be close, but their maximum distance exceeds $L_0$. As in §2, all differences are collinear by the determinant bound, giving the asserted spacing along one of the coordinates. Thus other contributions cancel at most
$$
 m K C^2(1+2B/L_0)<B/2
$$
positions of the first for sufficiently large $q$.

There are only boundedly many choices of $\mathcal D$. Fix one that works for $\gg_m R$ primes. Its application to these rows leaves weight at least $B/2$ per row. Each resulting support is covered by a bounded number of strings in steps $a_j/i$, so (3) bounds their total ordered pairwise intersection by $O_m(BR)$.

## 4. Extracting independent rows

Retain each of these rows independently with probability $\eta$, a small positive constant depending only on $m$. The expected number retained is $\gg_m\eta R$. Any retained row without a position unique to it contributes at least $B/2$ to the total ordered intersection among retained rows. The expected number of such rows is consequently $O_m(\eta^2 R)$. Choose $\eta$ small enough. Some selection has $\gg_m R$ rows with unique positions and these are independent.

The difference operator is the same for this whole selection. Its inputs have included the coordinate zero. Hence the original rows have rank at least this large on all coordinates, losing at most one upon deleting zero. Since $R\asymp\sqrt q/(\log q)^{3/2}$ this proves (1).

[Small reproducible checks](audit_interval_rank.py) illustrate the counting and the removal of a periodic part. They do not verify an asymptotic estimate. The Lucas consequence uses the linked arithmetic drafts. No end-to-end Lean check or claim of priority is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and checks.
