# A density theorem with arbitrarily many prime factors

[Prime argument](ratio-density.md) · [Composite graph](composite-graph.md) · [Finite checks](audit-composite-density.py) · [Output](audit-composite-density.txt) · [Lean lemmas](CompositeDensity.lean) · [Kernel log](composite-density-checks.txt) · [Upstream sources](uniform-sources.md)

**Paper theorem.** Let $N>30$ be odd and squarefree, $D=\langle-1,2\rangle\subset U=(\mathbb Z/N)^\times$, $r=[U:D]$, and $k=\omega(N)$. For the quartets $(1,2,c,4c)$ at the infinity center, the proportion of $c\in U$ with **zero first terminal vector** is
$$
                       O_\epsilon(r^{-1+\epsilon})\qquad(0<\epsilon<1).
$$
This is uniform in $N$ and $k$. The bound tends to zero when $r$ grows. In particular $r\ge2^{k-2}$ by projecting to the $k$ Legendre symbols. Neither a favorable class group nor an assumption that the shifted exponents are units is used.

There is a separate uniform estimate for the real conditions needed in **global division**. For every fixed $\delta>0$ and every subgroup of index at most $N^{1/2-\delta}$, all but $o(|U|)$ choices of $c$ give at least two different least-root labels in every coset, simultaneously at all five centers. This hypothesis has a different role from the sign rank needed for **synchronization**. The latter rank is still open.

## 1. An active term even at a composite conductor

Work in the full algebra $\mathbb F_2[Z]/(\Phi_N)$, writing $\zeta$ for $Z$ modulo $\Phi_N$. Put $\eta_j=\zeta^j+\zeta^{-j}$ and $t_j=\sum_{g\in D}\zeta^{gj}$. These are the componentwise traces of $\eta_j$ on the real algebra. Multiplying out the first coordinate gives
$$
 A_c=\operatorname{tr}((\eta_1+\eta_2)(\eta_c+\eta_{4c}))
     =\sum_{s\in S} t_{4c+s},\qquad S=\{\pm1,\pm2,\pm4,\pm8\}.
$$
Indeed $t_{2a}=t_{-a}=t_a$. One residue field alone need not distinguish these vectors.

By the Chinese remainder theorem the monomials with unit exponents form a binary basis. To see this, tensor the prime cyclotomic algebras, using local roots with exponents the CRT idempotents. The map onto the full algebra is surjective since the product of the roots is $\zeta$, and dimensions agree. At each prime $q$ the nonzero exponents form a basis and exponent zero is their sum. Thus the coefficient of the basis monomial $u\in U$ in $t_a$ is the parity of
$$
       \#\{g\in D: u\equiv ga\bmod q\text{ for all }q\mid N,\ q\nmid a\}.
$$

Select at most two primes where $v_2(\operatorname{ord}_q 2)$ is maximal and minimal, using just one if equal. Projection of $D$ onto these primes has odd kernel. Indeed the order of 2 is the lcm of the local orders, and adjoining $-1$ doubles it unless all those valuations are the same positive integer. This criterion follows from the simultaneous congruences asking an exponent to be half each local order modulo that order. When the valuations are equal and positive one may take half the lcm.

For any $c$ choose $s$ among $\pm4,\pm8$ with $a=4c+s$ nonzero at the selected primes. At 3 at most two choices are forbidden, and at each other prime at most one. Take $u$ equal to $a$ on its nonzero coordinates and 1 elsewhere. Its coefficient in $t_a$ is one by the odd-kernel property. If $A_c=0$, the same coefficient must occur in another term with shift $t\ne s$. For some $g\in D$ this requires
$$
                4c+s=g(4c+t)\pmod q
$$
at every prime where neither side vanishes. We have allowed more solutions by ignoring all other coordinates. There are at most 28 ordered shift pairs.

## 2. Two bounds on the same set

Fix one pair. Let $C$ be the part of $N$ supported below 17, and let $J$ be the remaining primes. For each $c$ let $B\subset J$ consist of primes dividing $(4c+s)(4c+t)$. Count each exact set $B$ separately and write $z_B$ for its proportion in **all** units meeting the necessary condition. The shifts are distinct at every prime in $J$.

* Fixing $g$ leaves at most one residue for $c$ at each prime in $J\setminus B$ and at most two in $B$. Taking the union over $D$ gives $z_B\le \varphi(C)2^{|B|}/r$.
* The vector of Legendre symbols of $g$ has at most four possibilities. For each such pattern at $q\notin B$ in $J$, the map $c\mapsto(4c+s)/(4c+t)$ is injective where defined, so at most $(q-1)/2$ units work. Hence
$$
             z_B\le 4\,2^{-|J\setminus B|}\prod_{q\in B}\frac2{q-1}.
$$

Raise the first bound to $1-\epsilon$ and the second to $\epsilon$, multiply and sum over $B$. Including the shift pairs gives
$$
 \frac{\#\{c:A_c=0\}}{\varphi(N)}
 \le 28\left(\frac{\varphi(C)}r\right)^{1-\epsilon}4^\epsilon
 \prod_{q\in J}\left(2^{-\epsilon}+\frac2{(q-1)^\epsilon}\right).
$$
For fixed $\epsilon$ each factor is at most one after a fixed prime threshold. The small part $C$ divides $3\cdot5\cdot7\cdot11\cdot13$. This proves the theorem. The constants can be large and the bound can be vacuous at small $r$.

## 3. Real observations on the same quartets

Let $H\le U$ have index $h$ and $E$ be any coset. For $j\in E$ consider the two angles $(j/N,cj/N)$ modulo one. Each of the following two small open rectangles gives a fixed least-root label. Take the centers
$$
                  (10,1)/400,\qquad (10,6)/400
$$
and radius $1/4000$ in both coordinates. Write the four angles as $x,2x,y,4y$. In the first rectangle $y<4y<x<2x$, so the real roots $a,b,c',e$ obtained from these angles have both $R=(a-c')(b-e)$ and $T=(a-e)(b-c')$ positive. In the second $y<x<2x<4y$, hence both are negative and $R-T=(a-b)(c'-e)>0$. Thus 0 and $T$ respectively are least. All angles are in $(0,1/6)$, where $2\cos(2\pi x)$ and each of its four transforms $1/(2\cos(2\pi x)-v)$, $v=\pm1,\pm2$, are strictly monotone. Reversing the order preserves all product signs.

Here is a bound uniform over **all cosets of the chosen subgroup**. For frequency $(a,b)\ne(0,0)$, the normalized exponential sum on the angle pairs has absolute value at most
$$
                   \frac{h\sqrt{N\gcd(N,a+bc)}}{\varphi(N)}.
$$
Expand the coset indicator into its $h$ characters. By CRT, a local Gauss sum at $q$ has modulus at most $\sqrt q$ when $q\nmid a+bc$ and at most $q$ otherwise, also for the trivial character. The absolute bound does not involve the coset representative.

For any fixed such frequency the average of $\gcd(N,a+bc)$ over units $c$ is at most $O_{a,b}(2^k)$. If $b=0$ use $|a|$. Otherwise expand the gcd as a sum of $\varphi(m)$ over common divisors. At most $\gcd(m,b)$ residue classes modulo $m$ solve the linear congruence, and units project uniformly. Each divisor contributes at most $|b|$.

In each rectangle take a nonnegative continuous bump with positive integral. Approximate it uniformly by a trigonometric polynomial to within one quarter of the integral. This uses only finitely many fixed frequencies. If a coset misses a rectangle, at least one of the nonconstant sums has modulus above a fixed positive constant, by the triangle inequality. Squaring the displayed bound and averaging, the exceptional fraction for **any** missed rectangle or coset is therefore
$$
                     O\left(\frac{h^2 N\,2^k}{\varphi(N)^2}\right).
$$
There is no further factor of $h$. With $h\le N^{1/2-\delta}$ this is $N^{-2\delta+o(1)}$. The same argument gives a positive fraction of observations in each rectangle for every coset outside the exceptional set.

Under the [periodic-sign and ordinary-class hypotheses](unit-defect-progress.md#global-division-on-one-quartet), and when the Kummer coordinates have even finite valuations, this is the least-root condition for global division. At composite conductor the corresponding arithmetic hypotheses must be supplied. The proof gives no lower bound on the rank of the masked sign observations for synchronization.

## 4. Collisions and interval supply

For composite $N$ with every $N/q>5$, the four labels are distinct up to sign modulo each $N/q$ except possibly when $4c+s=0\bmod N/q$ for one of our eight shifts. Indeed the two internal pairs $1,2$ and $c,4c$ cannot collide then. The exceptional proportion is at most $8\sum_{q\mid N}1/\varphi(N/q)$, which tends to zero as $k$ grows since each denominator is at least $2^{k-1}$. Thus when $k\to\infty$ and $h\le N^{1/2-\delta}$, a proportion tending to one **simultaneously** avoids collisions, realizes both real labels on every coset and has nonzero first terminal vector at infinity. No independence of tests is assumed.

A separate consequence of [OpenAI family 021](uniform-sources.md) controls gaps in the supply of collision-free labels. For sufficiently large $k$, every interval of
$$
                         O(k^2/(\log\log(3k))^2)
$$
successive integers contains a collision-free unit. Let $m$ be the Jacobsthal length supplied there, and take two windows of length $m$ starting at $a$ and $a+m+4$. A deleted unit in each would give $x,y$ with $y-x\ge5$, and $4x+s,4y+t$ divisible by respective complements. Their common divisor given by the gcd of those complements is at least $3^{k-2}$. It divides $4(y-x)+t-s$, positive and at most $4(2m+3)+16<3^{k-2}$ for large $k$. This is impossible. This argument only supplies collision-free units in short intervals. The two density results are global.

For small fixed $k$ a collision may be unavoidable. At $679=7\cdot97$ four distinct signed labels cannot fit modulo 7. This is a structural limit of the unit-difference quartet argument even if one repairs the initial rank defect.

## 5. Verification boundary

[CompositeDensity.lean](CompositeDensity.lean) checks the companion term, local cardinality inequalities, union of product sets, a cleared-denominator interpolation step, the strict-count implication and the two-window argument under their inputs. [UniformProjection.lean](UniformProjection.lean) checks the separate [affine twist steps](uniform-projection.md). With the pinned Lean 4.34.1 toolchain and Mathlib search path run

~~~sh
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for f in CompositeDensity UniformProjection QuadraticLift
do
  lean -o "$out/$f.olean" "$f.lean" || exit 1
done
leanchecker -v CompositeDensity UniformProjection QuadraticLift
python3 -B audit-composite-density.py
~~~

The arithmetic, asymptotic estimates and upstream Jacobsthal input here are on paper. The audit compares reduction modulo the binary cyclotomic polynomial against an expansion using primitive exponents, including nonunit terms and the odd-kernel pivot choice. It checks identities and counts, not the underlying descent or asymptotic theorem.
