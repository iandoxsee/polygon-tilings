# Separating moving endpoints with arbitrary small primes

**Combinatorial proof draft for independent review.** In the [Lucas application](separated-signs.md), inertia lets us choose a multiplier freely at the largest prime $q$. We use this freedom to avoid all small ratios there. The smaller primes need no size hypothesis.

There is a complication. Two multipliers can agree at every large prime. To keep their endpoints apart, we fix the input at the small primes. We choose that input to block the only possible match across opposite endpoints.

## Statement

Let $m$ be odd squarefree with $k\ge2$ prime factors, largest prime $q$. Let $A$ be a subgroup of $(\mathbb Z/m)^\times$ containing all independent choices of signs at the primes. Put
$$
 d=|A|,\qquad r=|\operatorname{im}(A\to\mathbb F_q^\times)|,\qquad L=1000(d+k)(k+1),\qquad
 B=\prod_{\substack{p\mid m\\p\le L}}p,\qquad M=m/B.
$$
Suppose
$$
 q>\max\{(BL)^r,4dL^2+1\}. \tag{1}
$$
For an integer $0\le K\le(m-1)/2$ let $f(y)=[|y|_m\le K]$, with $|y|_m$ the least absolute residue in magnitude. If
$$
 \sum_{t\in A/\{\pm1\}} f(tx)
 \equiv\sum_{t\in A/\{\pm1\}} f(btx)\pmod2 \tag{2}
$$
for every unit $x\bmod m$ and every unit $b\equiv1\bmod m/q$, then $K=0$ or $(m-1)/2$.

It suffices to take $q>L^{kr}$. Indeed $r$ is even since the image contains $-1$, $k\ge2$ and $B\le L^{k-1}$ once $q>L$. The important point is that **only the order at the last prime** occurs in the exponent in (1). Even if there are many multipliers in $A$, a shift supported at $q$ gives them at most $r$ displacements.

![Choosing a small-prime residue to prevent a match at the opposite boundary.](separated-grid.svg)

## 1. Separating the large coordinates

Choose $b\bmod q$ to avoid every value
$$
 a\,u/v,\qquad a\in A\bmod q,\qquad 0<|u|,|v|\le L .
$$
There are at most $4dL^2$ forbidden residues. Take $b=1$ at every other prime of $m$. Then $b\notin A$ and $T=(A\cup bA)/\{\pm1\}$ has $d$ elements. Our hypothesis says the sum over $T$ is zero on all units.

Group $T$ by agreement up to sign modulo $M$, choosing representatives so members of each class agree exactly modulo $M$. This is allowed since $f$ is even. Between two different classes there is no relation
$$
 t u\equiv t' v\pmod M,\qquad |u|,|v|\le L \tag{3}
$$
except $u=v=0$. Across the two cosets this follows from the choice at $q$, and these cosets in particular give at least two different classes. In the same coset raise the equality modulo $q$ to the $r$th power. The ratio of the multipliers lies in $A$. Hence $u^r\equiv v^r\bmod q$. Both powers are nonnegative, since $r$ is even, and at most $L^r<q$. Hence $u=\pm v$. A nonzero such $v$ is invertible modulo $M$ because every prime dividing $M$ exceeds $L$. This would identify the classes.

## 2. A two-dimensional count

Suppose $t,t'$ are in different classes. Modulo either $H=M$ or $H=m$, for arbitrary constants $c,c'$ the pairs
$$
 (t x+c,t'x+c')\qquad(x\bmod H)
$$
hit a product of two circular intervals of $W$ consecutive positions in at most $6W/L$ places when $L\le W\le H/L$.

Lift both intervals to ordinary integers. The resulting points are distinct since $t$ is a unit. The differences lie in the lattice
$$
 \Lambda=\{(y,y')\in\mathbb Z^2:t'y\equiv ty'\pmod H\}.
$$
It has index $H$ since $t'$ is a unit. The shortest nonzero vector in maximum norm has length $s>L$ by (3). If $s\ge W$ at most one hit occurs. Otherwise fix one shortest vector $v$ and group the lifted points $z$ by the value of $\det(v,z)$. These determinants lie in a single residue class modulo $H$ since the determinant of any two vectors of $\Lambda$ is divisible by $H$. They vary in an interval of length at most $2sW$. Equal values place the points on a line parallel to $v$, which gives at most $1+W/s$ hits because the maximum-norm separation is at least $s$. Thus the number of hits is bounded by
$$
 (1+2sW/H)(1+W/s)\le 2W/s+4W^2/H\le 6W/L.
$$

## 3. Short intervals

Take the shorter of the centered interval and its complement, denoted by $I$, of length $W=\min(2K+1,m-2K-1)$. Since $d$ is even the parity relation holds also for the indicator of this interval. Suppose $K$ is nontrivial. Then $I$ contains a unit, namely 1 for the centered interval and $(m-1)/2$ for its complement.

If $W\le M/L$, choose any $t\in T$. A second member of its class cannot also hit $I$ for a unit $x$. The two values would differ by a nonzero multiple of $M$. If $W<L$, two different classes cannot both hit either. Doubling the residues of $I$ puts them within distance $W-1$ of zero, giving a forbidden short relation (3) between the two doubled values. Neither value is zero modulo $M$ since $x$ is a unit. Thus even one unit hit contradicts the parity.

For $L\le W\le M/L$ the number of unit hits of $t$ is at least
$$
 W\varphi(m)/m-2^k\ge W/(k+1)-2^k
$$
by inclusion-exclusion and the bound $p_i\ge i+1$ for the ordered primes. All different classes combined supply at most $6dW/L$ possible matches by §2 with $H=m$. The lower bound exceeds this since $W\ge L$, $2^k\le d$ and $L=1000(d+k)(k+1)$.

## 4. The long interval and its two edges

Suppose now $W>M/L$. Choose a set $C$ containing one representative of each residue of $T$ up to sign modulo $q$. There are precisely $r$ such classes, since the two cosets are disjoint there, each of size $r$ before identifying signs. Use the $q$ vectors
$$
 \big((t y\bmod q)/q\big)_{t\in C}\qquad(y\bmod q)
$$
in the $r$-dimensional unit cube. Two occupy one box of side $1/(BL)$ by (1). Call their nonzero parameter difference $u\bmod q$. Thus $|tu|_q<q/(BL)$ for every $t\in T$, since magnitude ignores signs. Put $z'=(M/q)u$ and $z=Bz'$. This shift is zero at every prime except $q$. Since $|tz|_m=(m/q)|tu|_q$, we have
$$
 D=\max_{t\in T}|tz|_m=B\max_{t\in T}|tz'|_M<M/L.
$$
Moreover $D/B>L$. Otherwise use two different classes to produce (3) with the two least residues of their products with $z'$ as the small numbers. They are nonzero since $z'\ne0$ modulo $M$.

Compare (2) at $x$ and $x+z$, restricting to $x$ such that both are units. For each multiplier $t$, its indicator changes on exactly two intervals of values of $t x$, each of length $|tz|_m$. Indeed the displacement is shorter than both $I$ and its complement. Writing $I=[a,a+W)$ in circular notation, for a positive displacement $v$ these two intervals are
$$
 [a-v,a),\qquad [a+W-v,a+W).
$$
For negative $v$ they are $[a,a-v)$ and $[a+W,a+W-v)$. In each case the second is the first translated by $W$.

Choose a multiplier $t$ attaining $D$. Call the first change interval $J$. We will arrange that whenever $tx\in J$, no other member $t'$ of this class changes. The choice of $z$ ensures $t'z=tz\bmod m$ because $M\mid t'-t$ and $B\mid z$. Hence $t'$ has exactly the same two change intervals. A simultaneous hit of $J$ is impossible on units since $J$ has length $D<M$ and the two values differ by a nonzero multiple of $M$.

For $t'x\in J+W$, the residue of $(t-t')x$ must lie in
$$
 -W+[-D+1,D-1]\pmod m .
$$
This interval contains **at most one multiple of $M$ modulo $m$**, since $2D<M$. Crucially it is the same candidate for every such $t'$. If there is none or if it is zero there is no possible match on units. Otherwise write it as $b_0 M$ with $0<b_0<B$. Pick a prime $p\mid B$ not dividing $b_0$, possible since $B$ is squarefree. Fix a unit $c\bmod B$ with
$$
 t c\equiv b_0 M\pmod p .
$$
This is possible because $B$ and $M$ are coprime. For $x\equiv c\bmod B$, a match would force $t'x\equiv0\bmod p$, impossible. When no restriction is needed, choose any unit residue $c$ modulo $B$, including the sole residue for $B=1$.

## 5. Counting inside the chosen residue class

Write $x=c+By$ with $y\bmod M$. For any multiplier $u$, let $c_u$ be the least nonnegative residue of $uc$ modulo $B$. Then
$$
 ux=c_u+B\left(uy+(uc-c_u)/B\right)\pmod m.
$$
A change interval for $u$ restricts the coordinate in parentheses modulo $M$ to a circular interval of length $|uz|_m/B$. The length is exact because $B\mid z$. In particular $tx\in J$ selects exactly $D_0=D/B$ values, with $L<D_0<M/L$.

At primes dividing $B$ both $x$ and $x+z$ are already units. At each prime $p\mid M$ we lose at most two residue classes of $y$, hence at most $2(D_0/p+1)$ positions in the interval in the $t$ coordinate. This costs at most $4kD_0/L$ in all since $p>L$ and $D_0>L$.

For every multiplier in a different class, enlarge each change interval in its coordinate to length $D_0$. By the affine count of §2 with $H=M$ there are at most $12D_0/L$ simultaneous changes per multiplier. The total loss including nonunits is at most
$$
 (4k+12d)D_0/L<D_0 .
$$
Some allowed $x$ therefore has exactly one change. This contradicts the two equal parities and proves the assertion.

In [GridParity.lean](GridParity.lean), **isolate** proves this last contradiction from the bounds on exclusions and simultaneous changes. Use the empty set for the distinguished multiplier and for the others in its class. Lean checks the union bound and the change in the sum in any additive commutative group, including the binary field. The theorem **simultaneous** in the same file proves the simultaneous approximation in §4 for any number of representatives and any positive box parameter. The lattice estimate, the conversion to the shift modulo $m$ and the arithmetic hypotheses remain on paper. From [the Lean project](../../lean/) run `lake build FirstPrimes.QuarterObstruction` followed by `lake env lean ../lucas-frontier/sieve/GridParity.lean`.

The [sample checks](audit_separated_grid.py) illustrate the arithmetic behind each count on small moduli. The proof concerns the interval implication only. It does not establish the hypotheses of (2) for an arbitrary sequence. There is no end-to-end Lean verification or priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
