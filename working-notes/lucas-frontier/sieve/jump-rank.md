# Missing unit signatures in a complex Lucas counterexample

**Proof draft for review.** Fix coprime odd integers $P,Q$ with $\Delta=P^2-4Q<0$ and nontorsion ratio of the roots $\alpha,\beta$ of $X^2-PX+Q$. Let $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. Consider cube-full $n$ prime to three with at least two distinct odd prime factors. Write $q$ for the largest, $H=n/q^{v_q(n)}$, and $k$ for the product of the **odd** primes of $H$.

Suppose no prime outside $\Delta$ first divides $U$ at $n$ to odd valuation. For sufficiently large $q$ the signature deficiency of the units in $L=\mathbb Q(\zeta_q)^+$ must satisfy
$$
 \frac{q-1}{2}-\operatorname{rank}_{\mathbb F_2}(\text{unit signatures})
 \gg \sqrt{q/k}\gg q^{1/3}.
$$
At every higher level $q^j$ through $q^{v_q(n)}$, §3 forces at least a constant times $\sqrt{q^j/k}$ **new** missing dimensions. A signature records one bit per real embedding, one for a negative value. A small deficiency for the explicit circular units suffices to exclude failure since they are among the units. **We have no uniform upper bound adequate for this purpose.**

The difficulty with odd $P,Q$ is a unit factor at two. Keep it. Dividing by the unit gives an unramified extension at every finite place. At infinity the same unit contributes a known pattern of signs. We show that its difference from the actual signs has many independent translates, even when the two patterns almost coincide.

## 1. A sign vector perpendicular to all units

Use [the return theorem](quartic-return.md). With $m=\operatorname{rad}(n)$ and $t=n/m$, the size condition holds since $t\ge m^2$. We have $q\equiv-1\bmod24$, $H\mid(q+1)/2$ and $C_n=\Phi_n(\alpha,\beta)=-qY^2$. In particular $5\le k\le H^{1/3}\le q^{1/3}$. Write $d=(q-1)/2$, $G=\mathbb F_q^\times/\{\pm1\}$, $h=m/q$, so $h=k$ or $2k$. For $i\in G$ take
$$
 F_i(X)=\prod_{\epsilon=\pm1}\prod_{\operatorname{ord}(\xi)=h}
 (1-\zeta_q^{\epsilon i}\xi X),\qquad
 z=(\beta/\alpha)^t,\quad D_i=\alpha^{2t\varphi(h)} F_i(z).
$$
These are the [full real-field pieces](odd-return.md#2-how-many-square-classes). In particular $\prod_i D_i=C_n$, and all finite valuations of $D_i/D_j$ are even under failure. This uses disjointness off $q$ and equal valuations at the unique prime over $q$. We need none of the dyadic alternatives in that note.

The trace $z+z^{-1}$ is congruent modulo four to $1$ or $-1$ since $P^2/Q-2$ is odd and the trace recurrence at $\pm1$ takes values $\pm1$ at indices prime to three. Choose a primitive third or sixth root $w$ with this trace modulo four. Put $R_i=w^{-\varphi(h)}F_i(w)$. Reciprocity makes $X^{-\varphi(h)}F_i(X)$ an integral polynomial over $\mathcal O_L$ in $X+X^{-1}$. Hence
$$
 D_i\equiv Q^{t\varphi(h)}R_i\pmod4,\qquad
 \prod_i R_i=w^{-\varphi(m)/2}\Phi_m(w)=1 .
$$
The last equality follows from the trace identity in [§1 of the return argument](quartic-return.md), since $w^q=w^{-1}$ and $\Phi_h(w)\ne0$. Thus the $R_i$ are units.

Every ratio $(D_i/R_i)/(D_j/R_j)$ defines a quadratic extension split or unramified at all finite places. At odd primes this follows from even valuations. At two the ratio is $1\bmod4$, so for its value $u$ the polynomial $X^2-X+(1-u)/4$ is integral with unit discriminant. Every local unit is a norm at finite places. By Hilbert reciprocity the signature of this ratio is therefore perpendicular to the signature of every global unit.

Let $F(i)=1+[D_i<0]+[R_i<0]$ over $\mathbb F_2$, using a fixed embedding. This has even weight since $d$ is odd and the products above have opposite signs. The signatures of the ratios include $F+gF$ for every multiplicative translate $gF$. Their sum over $g\in G$ equals $F$, by even weight and odd $d$. Thus the span of **all** translates of $F$ is perpendicular to the unit signatures.

If $h=2k$ replace $z,w$ by $-z,-w$ and $h$ by $k$. Primitive $2k$th roots are the negatives of primitive $k$th roots, and $\varphi(k)$ is even, so the signs are unchanged. Up to inversion the two arguments now have angles $x$ and $1/l$ measured in turns, with $0<x<1/2$ irrational and $l=3$ or $6$. Pairing inverse roots gives real factors $2\cos(2\pi s)-2\cos(2\pi(i/q-j/k))$ for $s=x$ or $1/l$ and $j$ ranging over the units modulo $k$. The outside multiplier for $D_i$ is $Q^{t\varphi(k)}>0$. Each factor is negative precisely when $\|i/q-j/k\|<s$. No sample hits an endpoint by irrationality and $q\nmid lk$. The following lemma now applies.

## 2. Translates of a pair of circular interval counts

Let $q$ be a sufficiently large prime, $q\equiv3\bmod4$, $1<k\le q^{1/3}$ odd, squarefree and prime to $3$, and $l=3$ or $6$. On the circle $\mathbb R/\mathbb Z$ put
$$
 G_z(a)=\#\{j\in(\mathbb Z/k)^\times:\|a-j/k\|<z\}\pmod2
$$
where $\|\cdot\|$ denotes distance to the nearest integer. Let $0<x<1/2$ and put $f(a)=1+G_x(a)+G_{1/l}(a)$. Suppose no endpoint lands at $i/q$, $1\le i<q$. The vector $F(i)=f(i/q)$ is well defined on $G=(\mathbb Z/q)^\times/\{\pm1\}$. If its weight is even, then its multiplicative translates span a binary space of dimension
$$
 \gg \sqrt{q/k}.
$$
Consequently, if the translates are orthogonal to every unit signature, the signature deficiency is at least this large.

**Reason.** A translate $f(ba)$ has a known discontinuity close to the origin unless the two families of endpoints nearly coincide. In the latter case snap them to the same grid and search that grid for an uncancelled jump.

Put $B=\lfloor c\sqrt{q/k}\rfloor$ for a sufficiently small absolute $c$ (say $1/1000$). Take all integers $B\le b<2B$. We detect an isolated jump by finding two sample points, one on each side, whose values differ just in the row being tested. We work on the entire nonzero grid since reflection duplicates the coordinates.

First assume $\|kx\pm1/l\|>10kB/q$ for both signs. The reference word $G_{1/l}(ba)$ jumps at $a_b=1/(lk b)$, since $k\equiv\pm1\bmod l$ and $(k\pm1)/l$ with the appropriate sign is coprime to $k$. All reference jumps are on the grid of denominator $lk b$. Distinct rows $b,b'$ have their reference jumps at distance at least $1/(lk b b')$ from $a_b$, since $b\nmid b'$. This exceeds $10/q$. No jump of $G_x(ba)$ lies within $2/q$ of $a_b$ by the assumption. For another row $b'$, such a jump would force
$$
 \left\|\frac{b'}{l b}\pm kx\right\|\le4kB/q.
$$
For fixed $b$, either sign allows only $O(1)$ values of $b'$ by spacing $1/(lb)$. Draw an edge from $b$ to each such $b'$. Every induced subgraph has bounded average degree, so repeatedly selecting a vertex of bounded degree and deleting it and its neighbors yields an independent set of size $\gg B$. Taking the adjacent samples either side of $a_b$ now isolates each selected row.

Otherwise choose $x_0$ with $kx_0\equiv\pm1/l\bmod1$ and $|x-x_0|\le10B/q$. We have $0<x_0<1/2$ since the distance from either endpoint to this grid is at least $1/(6k)$. Choose $h=\pm lkx_0$ with $h\equiv k\bmod l$. In the snapped word, at a position $r/(lk)$ with $r\equiv k\bmod l$, the two jump indicators are
$$
 [\gcd(r,k)=1],\qquad[\gcd(r-h,k)=1].
$$
The other possible positions are their negatives. If $k\nmid h$, choose a prime $p\mid k$ with $p\nmid h$. By CRT take $r_0\equiv k\bmod l$, $r_0\equiv h\bmod p$, coprime to $k$. It gives an uncancelled jump. For each $b$ lift $r_0\bmod lk$ to $0<r_b<lk b$ coprime to $b$. Indeed, in $r_b=r_0+u lk$ impose $r_b\equiv1$ modulo all primes dividing $b$ but not $lk$, taking $0\le u<b$. Then $r_b/(lk b)$ is at distance at least $1/(lk b b')>100/q$ from every grid position of another row $b'$, again since $b\nmid b'$. Actual jumps move at most $10B/(bq)\le10/q$ from the snapped positions. Take samples at distances between $12/q$ and $14/q$ on either side. They detect each row separately, proving independence.

If $k\mid h$, every snapped jump cancels. The snapped value is one off the grid by evaluation at zero, using the pairing $j,-j$. Hence $F+1$ is supported on $O(kB)$ samples near the moved endpoints. It is nonzero since $|G|$ is odd and $F$ has even weight. The supports of any basis chosen from its translates cover $G$, as all translates together do. The dimension is therefore $\gg q/(kB)\gg B$. Replacing $F+1$ by $F$ loses at most one dimension, as required.

For $k=2u$, $u>1$ odd, squarefree and prime to three, one can first replace $k$ by $u$, $x$ by $1/2-x$ and $l$ by the other choice in $\{3,6\}$. The primitive $2u$-th roots are negatives of the primitive $u$-th roots, and complementary intervals give the same parity since $\varphi(u)$ is even. This reduction uses the assumption that no sample lies on an endpoint.

## 3. The deficit must grow at every higher level

Write $M=q^j$, $2\le j\le v_q(n)$, and let $\delta_j$ be the deficiency for **all units** of $\mathbb Q(\zeta_M)^+$. Under the hypotheses of §1 a failure would force, simultaneously,
$$
 \delta_j-\delta_{j-1}\gg\sqrt{q^j/k}.
$$
In particular at the cube the increase alone is $\gg q^{4/3}$. The implied constant is independent of $j$. Full units can also be replaced throughout by the circular signatures of the [prime-power test](windows.md). We give the argument because a lower bound on total deficiency need not be a lower bound on its increase.

**Arithmetic at level $j$.** In §1 keep $h=\operatorname{rad}(H)$ and replace $\zeta_q$ by $\zeta_M$, $m$ by $Mh$, and the exponent $t$ by $n/(Mh)$. The product of the $D_i$ is still $C_n$ by cyclotomic substitution. The product of the $R_i$ is still one since $w^{q^{j-1}}=w^{\pm1}$ and $\Phi_{Mh}(X)=\Phi_{qh}(X^{q^{j-1}})$. The degree $\varphi(M)/2$ remains odd. Away from $q$, two distinct pieces cannot vanish at the same prime. Indeed a prime divisor avoids $Q$, and reducing in a common splitting field would equate two products $\zeta_M^{\pm i}\xi$ with equal $M$-parts, forcing equal labels since $q\nmid h$. Comparing valuations in the product thus gives the same even valuations away from $q$. At $q$ total ramification gives equal valuations. All remaining steps of §1 apply. We obtain $F(i)=f(i/M)$ on unit labels, of even weight and perpendicular under translation to every unit signature.

**What to count.** The old subspace consists of words constant on every fiber of reduction modulo $M/q$. Summing on fibers and lifting back is the orthogonal projection onto that space since $q$ is odd. It preserves the signature space by the field norm and inclusion, and the projected signatures are precisely the old signatures. For circular signatures the same assertion follows by taking the norm of the sine unit $E_a(\zeta_M)$, giving $E_a(\zeta_{M/q})$ by multiplication over the $q$ lifts. Conversely the lifted lower unit is that product. Hence the dimension of the translated span of $F$ **modulo old words** is at most $\delta_j-\delta_{j-1}$.

**Isolating a jump twice.** Use §2 with $M$ in the grid spacing and in $B=\lfloor 10^{-3}\sqrt{M/k}\rfloor$. Keep just $q\nmid b$ in $[B,2B)$, still $\gg B$ choices. In the first two cases of that proof it supplies $\gg B$ rows with isolating centers
$$
 a_b=\frac{r_b}{lk b},\qquad \gcd(r_b,b)=1.
$$
In the first case $r_b=1$. Each center lies strictly between zero and one with denominator prime to $q$, hence off the grid. Choose the two samples on either side to be units. In the first case this may take a distance up to $2/M$, already allowed by the edge condition. In the second case the intervals of distances from $12/M$ to $14/M$ each contain a unit sample. Their difference isolates row $b$.

We need the same pair translated by $u/q$ for some integer $0\le u<q$, now with **no** difference in any selected row. Subtracting the two differences then annihilates every old word, as the translated samples have the same residues modulo $M/q$ as their originals.

![A four-point test isolates dilation seven after removing everything inherited from the preceding level.](jump-layer.svg)

The figure transposes the table to put the four sample points down the left. The first two straddle $1/(15\cdot7)$ and the other two use the shift $1/503$.

A jump in row $b'$ near the translated center requires, for one of the four choices $v=\pm kx,\pm k/l$,
$$
 \left\|\frac{b'r_b}{lb}+\frac{kb'u}{q}-v\right\|\le 28kB/M.
$$
For fixed $b'$ and $v$ this excludes at most $1+56kBq/M$ choices of $u$ by spacing. If $B<q/10$ the total excluded is at most $4B+224kB^2q/M<q$.

For $B\ge q/10$ we first count the rows that could exclude even one choice. Multiplying by $lbq$ and reducing modulo $b$ forces $qb'r_b$ within circular distance $28lkBbq/M$ of $lbqv$ modulo $b$. Since $qr_b$ is invertible modulo $b$ and $B\le b$, there are at most
$$
 1+56lkBbq/M \le 1+672\cdot10^{-6}q
$$
such rows per $v$. Each excludes at most one shift since $56kBq/M\le56\cdot10^{-6}q/B<1$. Again some shift remains. This proves independence modulo the old space.

**Complete cancellation after snapping.** In the last case of §2 the nonzero vector $F+1$ is supported in at most $2k$ arcs of radius $10B/M$, each shorter than $1/q$ since $j\ge2$. On the full grid a fiber has $q$ positions equally spaced by $1/q$, so no fiber can be entirely in this support. The same holds modulo reflection by representing a fiber above $\{\pm i\}$ with the lifts of $i$ alone. If $\tau$ generates the reduction kernel, $(1+\tau)F$ is thus nonzero, with support $O(kB)$. The covering argument in §2 gives translate rank $\gg M/(kB)$. As $1+\tau$ kills all old words, this proves the desired bound in the final case as well.

This argument leaves the actual size of the new deficiency open. In particular, it does not prove that the increase vanishes already at $q^3$.

### Beyond cube-full indices

The **higher-level** inequality holds more generally if $n$ is prime to three with at least two distinct odd prime factors and $t\ge C(P,Q)\varphi(m)$ for $m=\operatorname{rad}(n)$, $t=n/m$, and sufficiently large $q$. Keep the odd coefficient and complex-root assumptions. The [return theorem](quartic-return.md) then gives $q\equiv-1\bmod24$, $C_n=-qY^2$, $v_q(n)\ge2$ and $k\le H\le(q+1)/2$ under failure. Apply it just once to the original $m,t$.

Indeed the argument at $M=q^j$, $j\ge2$, needs $B\to\infty$, $kB/M=o(1)$, $20B/M<1/q$ and $2\varphi(k)<q$. All hold even with this larger $k$ since $M\ge q^2$, $k\ge5$ and $2\varphi(k)\le2(k-1)$. For the last case of §3 use the precise count $2\varphi(k)$ of moved endpoints. The level-one estimate in §1 still uses the smaller bound on $k$.

**Reproducible checks.** Run [audit_layers.py](audit_layers.py) with Python 3. On 1,576 even vectors from small interval examples the rank after quotienting out old words equals the rank of the differences along fibers. At $q=503$, $k=5$, $l=3$ and $x=61/500$, the two ranges of the shift count give $B=5$ at the cube and $B=113$ at the fourth power. At most one and two shifts respectively were excluded at any first reference jump. These tests concern the combinatorics alone. They do not assume a Lucas failure at these parameters.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with this draft. No priority or formal verification is claimed.

![Example showing distinct first jumps for four rows.](jump-rank.svg)

Run `python3 -B audit_jump_rank.py` to sweep interval endpoints in twelve finite samples. Elimination checked 2,818 vectors of even weight, including two tests of the even-$k$ reduction beyond the stated size range. The asymptotic estimate relies on the proof, not these computations.
