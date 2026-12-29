# How many fixed vectors does an odd symmetry need?

This is the finite algebra in the [fixed prime support draft](fixed-primes.md), verified in Lean. The number field input remains to be formalized.

Let $V$ be a finite vector space over the field with two elements. Two groups $G,H$ act linearly on $V$ and their actions commute. Assume $H$ is a 2-group. Write $W=V^H$ for the space fixed by every element of $H$.

**Detection.** If an element $u$ of odd order in $G$ fixes every vector of $W$, it fixes every vector of $V$.

The key is to look for a fixed vector **among the displacements** $ux-x$. They form an $H$-stable subspace. If it is nonzero, its nonzero vectors are odd in number. Their orbits under $H$ have sizes powers of two, so some nonzero displacement $ux-x$ belongs to $W$. By hypothesis $u(ux-x)=ux-x$. Adding the two equal displacements gives $u^2x=x$ in characteristic two. Since $u$ has odd order, it is a power of $u^2$. This gives $ux=x$, a contradiction.

The oddness assumption matters. A nonidentity shear $(x,y)\mapsto(x+y,y)$ has order two. It fixes every vector fixed by the group it generates, yet moves $(0,1)$.

## Detecting every binary group ring relation

For commuting elements $g_1,\ldots,g_s$ of odd order, each of the operators

$$
T=\sum_i g_i \qquad\text{or}\qquad T=\prod_i (1-g_i)
$$

vanishes on $W$ exactly when it vanishes on $V$. Sums here list elements with coefficient one, so for an abelian group of odd order this covers its entire binary group ring. For example, a relation $I+g+g^2=0$ on the fixed vectors holds on the whole space if $g$ has odd order.

Why can we pass from one symmetry to an arbitrary sum? For each $g_i$ some positive power of two is congruent to one modulo its order. Choose $t>0$ a common multiple of the corresponding exponents. In characteristic two, raising commuting operators to the power $2^t$ respects addition and multiplication. Hence $T^{2^t}=T$. In particular $T^2x=0$ implies $Tx=0$.

If $T$ were nonzero, its image would contain a nonzero $H$-fixed vector $Tx$ by the same orbit count as before. Vanishing on $W$ gives $T^2x=0$, a contradiction. This only detects operator relations. By itself it gives no lower bound on the dimension of the span of an orbit unless we know some relations are impossible.

## From detection to an order bound

The arithmetic application supplies vectors $w_g\in V$ satisfying

$$
g w_g=w_{g^2}+w_g,\qquad w_g=0\ \Longrightarrow\ g=1.
$$

Use a subgroup on which passage to the real quotient is injective. The full character space need not carry an action of that quotient. If $g$ acts trivially on $V$, cancellation gives $w_{g^2}=0$ and hence $g^2=1$. Detection now shows that **every nonidentity odd-order element moves a vector of $W$**.

Suppose $g$ has order $p^e$ for an odd prime $p$ and $e\ge1$. Pick $x\in W$ moved by $g^{p^{e-1}}$. Its period under $g$ divides $p^e$ but does not divide $p^{e-1}$, so it equals $p^e$. The orbit avoids zero. Consequently

$$
p^e < 2^{\dim W}.
$$

![A linear automorphism permutes the seven nonzero binary triples in one cycle.](fixed-actions.svg)

In the draft take $e=a-1$ for the generator of the odd principal units at $p^a$ with $a\ge2$. If the class group of the odd layer has 2-rank $r$ and that layer has $g_2$ primes above two, the inertia estimate yields

$$
p^{a-1}<2^{r+2(g_2-1)}.
$$

The abstract algebra behind the estimate is short. A central extension with a homomorphic section is a direct product. If the quotient group is abelian, so is the extension. After projecting away the chosen section, each of the remaining $d=g_2-1$ inertia groups contributes at most two binary generators. If killing those generators leaves a quotient of dimension at most $r$, the initial dimension is at most $r+2d$.

## The power of two

Suppose $b\ge4$ and $g$ has order $2^{b-2}$ in $G$. Write $T$ for its action on $V$. Then $T-I$ is nilpotent because $(T-I)^{2^j}=T^{2^j}-I$. If $\dim V\le2^{b-4}$, the nilpotence index gives $T^{2^{b-4}}=I$. The kernel condition would force $g^{2^{b-3}}=1$, a contradiction.

For nonnegative integers $C,D$, whenever $\dim V\le Cb+D$ the result is

$$
2^{b-4}<\dim V\le Cb+D\quad\Longrightarrow\quad b\le\max(10,C+D).
$$

Indeed $2^{b-4}\ge b^2$ for $b\ge11$ by induction. In the application $C,D$ may depend on the odd part of the conductor. The implications give no uniform threshold over varying prime supports.

## What Lean checks

Run `bash verify_fixed.sh` from this directory with the repository's Lean project set up. See the [script](verify_fixed.sh) and [recorded output](fixed-lean.txt). The declarations are in `FirstPrimes.FixedOdd`.

| File | Statements |
|---|---|
| [FixedOdd](FixedOdd.lean) | Detection on a finite additive group of exponent dividing two |
| [FixedClasses](FixedClasses.lean) | Kernel condition and faithful restriction for odd groups, including the bound $\#G\le 2^{(\dim W)^2}$ for odd $\#G$ |
| [FixedOrders](FixedOrders.lean) | Prime-power orbit bound and dyadic dimension obstruction |
| [FixedInertia](FixedInertia.lean) | Central splitting, commutativity and dimension cost of killing pairs of generators |
| [FixedOperators](FixedOperators.lean) | Product detection and equality of annihilator tests on the full and fixed spaces for commuting odd-order actions |
| [FixedBounds](FixedBounds.lean) | Both numerical bounds from the stated action and dimension hypotheses |

The proofs assume the actions, separating classes and numerical inputs. Establishing these for the Lucas application requires the square-class argument, cyclotomic and ramification facts, class field theory, and class number estimates in the draft. These files do not verify those steps or the Lucas theorem end to end.

Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex assisted with the arguments, formalization and writing.
