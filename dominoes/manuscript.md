# Multiplicative relations and minimum recurrences for domino tilings of rectangles and cylinders

**Research manuscript for independent review.** Computer-assisted proof proposal, developed with extensive use of Astra for the mathematics, programming and exposition. This version has not been refereed.

## Abstract

Let $D_k(l)$ count domino tilings of a $k$ by $l$ rectangle. We propose a basis of at most three elements for the integer multiplicative relations among the positive factors of the rectangle product. Its restriction to differences of subsets gives the four primitive identities conjectured by Guo and Tao. We obtain the minimum recurrence order of $D_k(l)^t$ in the length for every positive integer $t$. For $t=1$ the order is Stanley's degree multiplied by $7/8$ when $14\mid k+1$ and by $3/4$ when $30\mid k+1$, with both factors applied when appropriate. For $t>1$ a further parity effect occurs already at width six. The proof reduces all denominators to divisors of one modulus, verifies a cyclotomic norm condition on that finite set, and resolves the remaining factors by conjugation.

For single tilings of the cylinder $C_m\times P_{2l}$ with odd $m$, the same argument gives a reduction by a factor of $15/16$ precisely when $15\mid m$. This includes Perepechko's previously reported order 120 at circumference 15.

## 1. The problem and the main statements

Stanley gave an explicit denominator for the generating function of $D_k(l)$ and conjectured that its roots were simple. Guo and Tao disproved this and asked for a classification of coincidences [GT, Theorem 4, Question 8 and Conjectures 9–10]. In their first example, $k=13$, the original denominator has degree 128 and the reduced denominator has degree 112 [GT, Remark 5]. Throughout we include **all** rectangle lengths starting at zero, with $D_k(0)=1$.

Write $n=k+1$, $h=\lfloor k/2\rfloor$ and

$$
I_n=\{j/n:1\le j<n/2\},\qquad
c(u)=\cos(\pi u)+\sqrt{1+\cos^2(\pi u)}.
$$

**Theorem A (proposed).** The kernel of $e\mapsto\prod_{u\in I_n}c(u)^{e_u}$ on $\mathbb Z^{I_n}$ has as a basis the exponent differences of the following identities whenever their arguments belong to $I_n$.

$$
\begin{aligned}
c(1/7)&=c(2/7)c(3/7),\\
c(1/30)&=c(11/30)c(1/3),\\
c(7/30)&=c(13/30)c(1/3).
\end{aligned}
$$

The rank is therefore $[7\mid n]+2[30\mid n]$, where brackets denote indicators. The factors and identities are those of Guo and Tao. The assertion concerns **all integer exponents**, even when one factor occurs many times.

**Theorem B (proposed).** For $t\ge1$ an integer, let $s=t+1$. The minimum homogeneous constant-coefficient recurrence order of $D_k(l)^t$ in $l$ is obtained as follows.

* Start with $2^{[2\mid n]}s^h$.
* If $7\mid n$, replace one factor $s^3$ by $s^3-t^3$ for even $n$ or by $s^3-(t-1)^3$ for odd $n$.
* If $30\mid n$, replace one factor $s^5$ by $(2t+1)(4t^2+3t+1)$.

**Theorem C (proposed).** For odd $m\ge3$, let $Z_m(l)$ count perfect matchings of $C_m\times P_{2l}$, with $Z_m(0)=1$. The order of $Z_m(l)^t$ in $l$ is $s^{(m-1)/2}$, with one factor $s^4$ replaced by $s^4-t^4$ if $15\mid m$.

These are pointwise powers, counting ordered lists of tilings with repetitions allowed. Our proofs of B and C use A. The finite computations concern A alone.

## 2. The part requiring finite verification

We give the finite reduction here, with links to the [earlier proof and programs](all-widths.md) for cross-checking. It suffices to prove that **any integer relation is supported on reduced denominators in**

$$
\{3,4,5,6,7,8,10,12,30\}.
$$

We explain why no restriction on the size of the exponents enters this part. The earlier subset proof also exploited the fact that two unequal factors cannot cancel with unit exponents. We postpone that step and treat it differently.

### 2.1. A partner for each index

Let $N$ be the least common multiple of the reduced denominators with nonzero exponent. Reindex the same fractions with denominator $N$. Put $\zeta_b=\exp(2\pi i/b)$, $K=\mathbb Q(\zeta_{2N})$, and

$$
A_j=2\cos(\pi j/N),\qquad d_j=4+A_j^2=6+\zeta_N^j+\zeta_N^{-j}.
$$

Over $K$ adjoin the square roots of the $d_j$. Each automorphism acts on $\sqrt{d_j}$ through a sign character $\chi_j$. It sends $c(j/N)$ to itself or to its negative reciprocal. Apply the automorphism to a relation, take the logarithm of the absolute value, multiply by $\chi_i$ and average. By character orthogonality the remaining terms are exactly

$$
\sum_{j:\,d_i/d_j\in K^{\times 2}} e_{j/N}\log c(j/N)=0.
$$

The character criterion follows by testing whether $\sqrt{d_i}/\sqrt{d_j}$ is fixed. This includes the trivial character. In particular each supported $i$ must have a distinct supported partner $j$ with $Y^2=d_i d_j$ in $K$. Here we used only that each logarithm is strictly positive and $e_{i/N}\ne0$. A prior public argument for this separation and the use of the support denominator appears in [the October discussion](priority.md).

### 2.2. One modulus

We use the following computer-assisted lemma. If for every prime $p\mid N$ some $i$ prime to $p$ has a distinct partner as above, then $N$ divides

$$
B=2^{15}3^6 5^4 7^3 11^3 13^3 17^3 19^2 23^2 29^2
\cdot31\cdot37\cdot41\cdot43\cdot47\cdot53.
$$

Suppose $p^a\Vert N$ exceeds its allowance. Some supported $i$ is prime to $p$, by the definition of $N$. Fix a partner $j$ from Section 2.1. Write $z_t=\zeta_{2N}^t$. The square root $Y$ is a totally real algebraic integer and
$Y\equiv A_i A_j\pmod 2$. Indeed $(Y-A_iA_j)(Y+A_iA_j)$ is divisible by 4. If the first factor had valuation below that of 2 at any prime above 2, the second would have the same valuation, a contradiction.

**Coordinates.** Use a root $\xi$ of order the full $p$-part of $2N$ and the following modulus $M$.

* At 2 take $M=2^a$ with $a\ge16$.
* At odd $p\le29$ take $M=p^{a-1}>317$.
* At $p\ge31$ take $M=p$. Here $a\ge2$ or $p\ge59$.

For odd primes put $F=\mathbb Q(\zeta_{2N/M})$, and at 2 put $F=\mathbb Q(\zeta_{N/M})$. Splitting the coprime parts gives $z_t=u_t\xi^{h_t}$ with $u_t$ a root of unity in $F$ and $p\nmid h_i$. We have $\xi^M\in F$. Expand $Y=\sum_{s=0}^{M-1} y_s\xi^s$ with $y_s$ integral in $F$. This uses the cyclotomic integer ring $\mathbb Z[\zeta_{2N}]$. By degrees the powers form a basis except for odd $p$ with $a=1$, when their only relation is their sum. Call residues modulo $M$ slots. We include the factor $\xi^s$ in a term when comparing products in the same slot, so carries cause no change of magnitude or divisibility.

We may assume both $2h_i,2h_j$ are nonzero modulo $M$. Otherwise $d_j\in F$. Choose $\sigma$ fixing $F$ with exponent on $\xi$ equal to 3 at 2, to 2 at odd first powers, and to $1+p^a/M$ otherwise. Then
$(Y\sigma(Y)/d_j)^2=d_i\sigma(d_i)$.
The exponent is neither $1$ nor $-1$ modulo the order of the $p$-part of $z_i^2$. Thus the second radicand is distinct and gives an active replacement for $j$ after taking the representative in the half interval. The new square root has the same integrality and congruence properties.

**Size.** Put $A=h_i+h_j$, $B'=h_i-h_j$ in the slot group. The main slots $C=\{\pm A,\pm B'\}$ come from $A_iA_j$. At odd primes their number $c$ is four or three, with $d=4$ or $2$ nonzero slots respectively. Let $\mathcal M$ denote mean squared absolute value over embeddings. Every nonzero algebraic integer costs at least one in this mean by its norm. Set $S=\sum_s\mathcal M(y_s)$ and $T=\mathcal M(Y)$. The trace of $d_i d_j$ gives

$$
T=36+12(C_i+C_j)+2(C_{i+j}+C_{i-j}),\qquad
C_t=\mu(m_t)/\varphi(m_t),\quad m_t=\operatorname{ord}(\zeta_N^t).
$$

Indeed $C_t$ averages the primitive roots of order $m_t$ by Möbius inversion. All four orders exceed one, giving $C_t\le1/2$. For $2h_t\ne0$ the order is divisible by $p^2$ in the basis cases, giving zero, and by $p$ otherwise. Orthogonality over extensions of each embedding of $F$ gives $S=T\le38$ in the basis cases. At odd first powers the omitted image $\xi=1$ gives instead

$$
W=(p-1)T=\sum_{s<t}\mathcal M(y_s-y_t)\le
U=\begin{cases}36p-8&c=4,\\37p-11&c=3.\end{cases}
$$

Here $|C_t|\le1/(p-1)$ for an active index, and at most one of $i\pm j$ is inactive.

At first powers subtract a most frequent coefficient outside $C$ from every coefficient. Expanding $(Y-A_iA_j)/2$ shows coefficientwise congruence modulo 2, since the common ambiguity is zero modulo 2 at a normalized off-main zero. In the basis cases the congruence follows immediately. Each nonzero main slot at odd primes therefore has coefficient congruent to a root of unity. An occupied slot outside $C$ is an **extra**, with coefficient $2u$ for integral $u$.

At first powers write $k'=p-c$ and let $x$ count extras. The largest off-main multiplicity is $k'-x$. At least $k'x/2$ off-main pairs differ, and at least $x(k'-x)$ differ by comparison with zeros. Every nonzero main differs from every off-main coefficient. Hence

$$
\max(2k'x,4x(k'-x))+dk'\le U,\qquad
(k'-x)S\le U,\qquad S\ge 4x+d .
$$

Since $U<(k')^2$ for $p\ge59$, we have $2x<k'$, making normalization unique. Opposite terms are now conjugate by reality, also true directly in the basis cases.

**Separate coefficient equality.** Group $Y^2-P$, $P=d_i d_j$, by slot. In the basis cases every group vanishes. At first powers all coefficients equal some $\delta$. For $p\ge101$ the bounds give $c+x\le13$ by substituting $x=14-c$ on the increasing half of $x(k'-x)$. Thus at most $\binom{14}2+9=100$ groups are used and $\delta=0$.

For the remaining first powers $59\le p\le97$ use [ambiguity.js](ambiguity.js). A direction is a nonzero slot up to sign. The only possible nonzero targets in $P$ are

$$
2A,\quad 2B',\quad A+B',\quad A-B'
$$

up to sign and omitting zero. If $\delta\ne0$, every nonzero off-target slot needs a representation. Modulo 8 only extra diagonals $4u^2$ and extra-main terms $4uy_s$ can contribute there. Call these hits, allowing the central main term even if empty. Distinct extras paired together contribute multiples of 8.

* If $\delta$ is nonzero modulo 8, every off-target slot needs a hit.
* Otherwise a unique hit must vanish modulo 8. For a nonzero main slot this forces $2\mid u$, charging at least 12 more in $S$. For a diagonal, integrality of $u^2/2$ forces $\mathcal M(u)\ge2$ by the norm, charging eight more for the opposite pair. Apply these exclusions only when the increased minimum exceeds $U/(k'-x)$. Impose no such charge for a central main slot.

Loop over all $x$ satisfying the bounds, requiring even $x$ when $c=3$. There are at most eight signed targets (four if $c=3$), $(c+1)x$ hits and $\binom{x}2-\lfloor x/2\rfloor$ distinct extra pairs away from zero. Skip if their sum is below $p-1$. Scale one nonzero main direction to 1. For $c=4$ try each other direction up to inversion by swapping mains. Try every subset of $\lfloor x/2\rfloor$ other directions with a central extra exactly for odd $x$. Neither possibility for a nonzero discrepancy survives. The [second enumeration](audit-ambiguity.js) also excludes it.

**Integer weights.** With separate equality the constant group, averaged over embeddings, gives $S=36$ for four odd-prime main slots and $S\le38$ for three, since the latter permits one additional conjugate pair of unit terms in $P$. Retain the nonzero main directions and all occupied nonzero directions. Each additional pair costs eight. For odd $p$ there are at most six directions, and six requires four main slots and empty center. At 2 include even unoccupied main directions and allow one extra self-opposite slot $M/2$. There are at most seven directions.

Give the $r$ retained directions integer variables $w_s$, with $w_{-s}=-w_s$ and $2w_{M/2}=0$ when applicable. Include slot zero with weight zero except in the six-direction odd case. Impose all equations $w_s+w_t=w_u+w_v$ when $s+t=u+v\bmod M$ among the allowed slots. The actual residues solve this system modulo $M$.

The matrix must have full rational column rank. Otherwise choose a nonzero integer solution, let $H(X)=\sum_{y_s\ne0}y_s\xi^s X^{w_s}$, $u=w_A+w_{B'}$, $v=w_A-w_{B'}$. Separate equality gives

$$
H(X)^2=(6+z_i^2X^u+z_i^{-2}X^{-u})
        (6+z_j^2X^v+z_j^{-2}X^{-v}).
$$

Every term uses the same weight as the other terms in its slot, with constants represented by opposite slots. For $u\ne0$ the first factor has $2|u|$ simple nonzero roots from $z_i^2 X^u=-3\pm\sqrt8$. They must all be shared and conversely. Thus $|u|=|v|$ and the two factors agree by their middle coefficient 6, contradicting $d_i\ne d_j$ at 1. Interchange the factors if needed. If $u=v=0$ both main weights vanish and $H$ is constant. Any remaining nonzero weight occurs on occupied slots whose terms cannot sum to zero, by the basis property or independence of a proper subset at first powers. This proves full rank.

Choose $r$ independent rows with determinant $\Delta$. By the adjugate, $\Delta$ kills the residues, hence $M\mid 2h_i\Delta$. Each row has absolute sum at most four. At 2 this gives $2^{15}\le M/2\le|\Delta|\le4^7$, impossible. For odd $p$, $M\mid\Delta$ and in rank six $2M\mid\Delta$ since all row sums are even. Rows of type $4e_i$ or $\pm2e_i\pm2e_j$ contradict distinct nonzero directions. Thus squared lengths are at most ten.

**Excluding $M>317$ at small odd primes and $p\ge101$ at large ones.** For small odd primes Hadamard first forces rank six since $10^{5/2}<317$. Hence $2M\le1000$, leaving $M=343,361$ (the only powers of primes through 29 in this interval). In either range 3 is now invertible, ruling out a lone entry of magnitude three. Rows of squared length above six must therefore be $\pm3e_i\pm e_j$. Draw an arrow $i\to j$. There is at most one incoming and one outgoing arrow at each vertex, by independence and distinctness up to sign. A cycle of length $b\le6$ forces the underlying prime to divide $3^b\pm1$. The pairs are

$$
(2,4),\ (8,10),\ (26,28),\ (80,82),\ (242,244),\ (728,730).
$$

Only 343 remains possible for a cycle, with $b=3$ or 6. Its rows use only cycle columns and have subdeterminant of magnitude $3^b\pm1$, divisible by 7 at most once. The complementary determinant would be a nonzero multiple of 49 yet at most $10^{(6-b)/2}<49$. Thus the arrows form paths, including isolated vertices.

For $M=343,361$ there must be at least five arrows, since otherwise $|\Delta|\le10^2\cdot6=600$. A single path of five arrows leaves, after signs and reordering, the last row dotted with $(1,3,9,27,81,243)$ as determinant up to sign, by unit pivots. This is bounded by $2\cdot243+81+27=594$ since the row has squared length at most six. This contradiction finishes the small primes.

For $p\ge101$ we need $r=5,6$, and the number $b$ of arrows satisfies

$$
10^b6^{r-b}\ge \begin{cases}p^2&r=5,\\4p^2&r=6.\end{cases}
$$

Since $b\le r-1$ it suffices to check primes through 389. Use [directions.js](directions.js). Retain the least allowed number of arrows and partition $r$ into $r-b$ path lengths in vertices. Order longest first, scale the first start to 1 and try all remaining starts, sorting those of equal length after the first. Follow multiplication by three up to sign, requiring distinct directions.

For any support count unordered representations of each nonzero slot as a sum of two occupied slots, allowing repetition. Try both center occupancies for $r=5$. A singleton representation gives a nonzero square or twice a nonzero product, so its slot must be a target. Try all main directions from the support, also allowing one zero. Finally, if a nonzero multiplier takes the directions into $(-p/4,p/4)$ in centered residues, those representatives give nonzero integer weights, since any difference of two pair sums has magnitude below $p$. This contradicts full rank. The program allows extra label choices, including repeated main directions. Among 12,269,823 path assignments, 423 reach this last test and all are excluded. See also the [rooted enumeration](audit-paths.js).

**Excluding $31\le p\le97$ when separate equality is known.** Use [separate.js](separate.js) for $1\le r\le6$. Scale any occupied direction to 1, enumerate remaining directions in increasing order and allow either center occupancy below rank six. Try two distinct main directions, or one nonzero main and one zero below rank six. Apply the singleton and multiplier tests above. Only ranks five and six require further exclusions.

For rank five with three main slots write the terms of $A_i A_j$ as $w,\bar w$ at $\pm A$ and $D=v+v^{-1}$ at zero, where $w,v$ are roots of unity. Here $v$ is $z_i z_j$ or $z_i/z_j$ up to inversion, so $v\ne\pm1$. The target coefficient including its root of unity at $A$ is $6wD$. It cannot have a singleton representation. This is immediate if $D=0$. Otherwise $D/2$ is nonintegral since all its conjugates have magnitude strictly below one. With empty center a singleton contribution is divisible by 4, impossible. With occupied center the pair must be $A,0$. Its product has magnitude $3|D|$ in each embedding, costing at least six in total mean squares by the norm and arithmetic-geometric mean inequality. The opposite main costs at least one and four extra pairs cost 32, exceeding 38.

For four main slots let $w,v$ be the prescribed roots at $A,B'$ and write the actual terms as $\lambda w,\nu v$ with $\lambda,\nu\equiv1\bmod2$. The target diagonals are $w^2,v^2$ and the crosses $6wv,6w/v$, adding contributions on coincidences.

* In rank five a singleton cross forces $\lambda\nu=3$ or $\lambda\bar\nu=3$. Thus $|\lambda|^2+|\nu|^2\ge6$ in every embedding. Three extra pairs cost 24, forcing equality throughout, no center and both magnitudes $\sqrt3$. A second singleton is impossible. A singleton diagonal requires magnitude one, while two singleton crosses force $\nu$ real with $\nu^2=3$, contradicting $\nu^2\equiv1\bmod4$.
* In rank five with empty center any extra $2u$ has $\mathcal M(u)\le2$, since the other pairs cost at least 20 of 36. Thus $2\nmid u$. Away from targets and doubles of occupied slots, exactly one extra-main representation is impossible modulo 8.
* In rank six all costs are minimal. Each main and halved extra is a unit of magnitude one in every embedding. In fact $\lambda,\nu=\pm1$, since an integral $(1-\lambda)/2$ has conjugates of magnitude at most one and if nonzero must have equality everywhere. Subtract $P$. The main diagonals cancel. Both residual crosses have magnitude four or both eight according to $\lambda\nu$. Extra diagonals and extra-main terms have magnitude four, distinct extra pairs eight. Each is the specified integer times a unit. At any nonzero slot a lone four cannot cancel modulo 8, and with no fours a lone eight cannot cancel. Try both common cross magnitudes.

No configuration survives, also by the [second implementation](audit-separate.js). This proves the modulus lemma. The calculations use only the partner property and do not bound the original integer exponents. Earlier work in [S1478](priority.md) treats a fixed finite set of primes with a modulus depending on that set.

### 2.3. Finite norm and orbit tests

For $m>2$ let $F_m=\mathbb Q(\zeta_m+\zeta_m^{-1})$. Pairing inverse roots in the cyclotomic product for $\alpha=1+\sqrt2$, $\beta=1-\sqrt2$ gives

$$
L_m=N_{F_m/\mathbb Q}(6+\zeta_m+\zeta_m^{-1})
=\prod_{v\mid m}P(v)^{\mu(m/v)},\qquad
P(v)=\frac{\alpha^v-\beta^v}{\alpha-\beta}.
$$

Here $L_m=\Phi_m(\alpha,\beta)$ in homogeneous notation, since $(\alpha-\beta z)(\alpha-\beta/z)=6+z+z^{-1}$. Put $r=\operatorname{rad}(m)$ and $v=m/r$. Then $L_m=\Phi_r(\alpha^v,\beta^v)$. We require an odd prime outside $m$ to odd valuation for each $m\mid B$, $m>2$, except 7 and 30.

First $v_2(P(j))=v_2(j)$ by the recurrence modulo two and $P(2j)=2X_jP(j)$ with $X_j=(\alpha^j+\beta^j)/2$ always odd by recurrence. Möbius inversion gives odd $L_m$ unless $m$ is a power of two, when its valuation is one. If an odd $q\mid m$ divides $L_m$, reduction of $\Phi_r$ modulo $q$ gives $\Phi_{r/q}^{q-1}$ by the quotient identity for adding a prime. Thus $(\alpha/\beta)^v$ has order $r/q$. Frobenius fixes or interchanges the roots, so $r/q\mid q\pm1$. In particular $q$ is the largest prime of $r$. For $r=q$ an odd prime, order one is impossible since $v$ is a power of $q$ and $\alpha-\beta$ is nonzero modulo $q$.

It therefore suffices to disprove squareness of $D L_m$ for $D=2$ at powers of two and $D=1$ elsewhere, and additionally $D=q$ for mixed supports with $r/q\mid q\pm1$. Five or more distinct primes cannot require the extra test since $2\cdot3\cdot5\cdot7>54$. Enumerate every nonempty subset of primes of $B$, then take exponents in $v$ from zero through one less than their exponents in $B$. Omit exactly $2,7,30$. The count is $\prod_{p\mid B}(1+v_p(B))-4=247{,}726{,}076$, with 6,093 extra tests.

**Three implementations.** Each test ends with a negative quadratic character at an odd prime, which excludes a square. [verify53.js](verify53.js) and [replay53.js](replay53.js) use the Möbius product, requiring all Pell terms used at a witness to be nonzero. Inverses have unchanged quadratic character. Pell residues repeat from the starting pair since the transition is invertible. See the [implementation details](all-widths.md).

The third program [cyclo-check.cpp](cyclo-check.cpp) avoids Pell numbers. At split primes $\ell>53$ below 4000, choose a square root of 2 and put $g=\alpha/\beta$ modulo $\ell$. We need just the character of $\Phi_r(g^v)$ since $\beta^{\varphi(m)}$ is a nonzero square. For each $x$ in the subgroup generated by $g$ tabulate the order $d_x$ and the quadratic character $s_x$ of the leading coefficient in $\Phi_r(x(1+T))$. Begin with $r=1$, the polynomial $X-1$. On adjoining a new prime $p$ use $\Phi_{rp}(X)=\Phi_r(X^p)/\Phi_r(X)$, giving

$$
d'_x=d_{x^p}-d_x,\qquad
s'_x=s_{x^p}s_x\left(\frac p\ell\right)^{d_{x^p}} .
$$

Indeed $(1+T)^p-1$ starts with $pT$. All orders are zero or one by separability. This also handles intermediate zeros without division by zero. Accept only order zero and negative sign after multiplying by the character of $D$. The program checks the number of orders separately at each support size against the coefficients of $\prod_{p\mid B}(1+v_p(B)X)$ with exclusions. The radical fits in 65 bits, $v$ in 71, and $m$ itself need never be formed. All three computations succeeded. No general Sylvester–Pell hypothesis enters.

Here is why an odd valuation can be used even when its prime ramifies in $K$. If $a\in F\subseteq K$ is nonzero with a square root in $K$, then $\sigma(\sqrt a)/\sqrt a\in F$ for every $\sigma$ in the abelian Galois group of $K/\mathbb Q$. Each automorphism fixing $F$ acts by the same sign on both numerator and denominator. Thus the parities of valuations of $a$ in $F$ are constant on conjugate primes.

For an order $m$ passing the test and $[F_m:\mathbb Q]\ge3$, a prime ideal of odd valuation on one conjugate of $d_j$ divides no other conjugate. Indeed reduction preserves the order of the roots of unity and $u+u^{-1}=v+v^{-1}$ gives $u=v^{\pm1}$. The quotient of two different conjugates has odd valuation there and valuation zero at a prime for a third conjugate. Therefore their square classes in $K$ differ. Their class stabilizers fix exactly $F_m$. If classes from two such orders $m,h$ coincide we must have $F_m=F_h$. Put $g=\gcd(m,h)$. Each unit modulo $m$ congruent to 1 modulo $g$ lifts to a unit modulo $2N$ equal to 1 modulo $h$, so must be $\pm1$ modulo $m$. If $g\le2$ this contradicts the degree. Otherwise only $+1$ works. Surjectivity of reduction gives $\varphi(m)=\varphi(g)=\varphi(h)$, allowing distinct orders only for $g,2g$ with $g$ odd. The same odd witness misses both orders, so in the common field the reduction separates both lists simultaneously. A quotient across the two lists again has unequal valuation parities at conjugate primes.

The remaining small orders $3,4,5,6,8,10,12$ have orbits of size at most two. Orders 7 and 30 have orbits of size one by the three displayed identities. In a three-term identity Section 2.1 would give a singleton term unless all three classes agree. This proves the support claim.

## 3. Integer relations at the exceptional orders

### 3.1. Checking the generators

Here are direct verifications of the identities in Theorem A. Write $X,Y,Z$ for twice the cosines at the three sevenths, in numerator order. Then $X^3-X^2-2X+1=0$, $Y=X^2-2$, $Z=X^2-X-1$. Substitution gives

$$
X^2-Y^2-Z^2=2X^2-5>0,\qquad
(2X^2-5)^2=(4+X^2)Y^2Z^2.
$$

The inequality uses $X>\sqrt3$. Thus $X^2-Y^2-Z^2=YZ\sqrt{4+X^2}$. For a positive variable in place of $X$ the difference between the sides is strictly increasing since $YZ<4$. The quantity $2\sinh(\operatorname{arsinh}(Y/2)+\operatorname{arsinh}(Z/2))$ solves the equation by addition of hyperbolic functions. This proves the first identity.

For $(a,b)=(1,11),(7,13)$ put $A_j=2\cos(j\pi/30)$ locally. Product-to-sum gives

$$
A_a^2+A_b^2-\sqrt5 A_aA_b=1,\qquad
\sqrt{4+A_b^2}=2A_a-\sqrt5 A_b.
$$

The second expression is positive since $A_a>\sqrt2$ and $0<A_b<1$. Hence $A_a$ is twice the hyperbolic sine of $\log c(b/30)+\log c(1/3)$, proving the other two identities.

### 3.2. Removing the two-element orbits

At each of $5,8,10,12$ only two factors occur. The [exceptional-order valuation argument](orders.md#2-the-exceptional-orders) separates these orders from one another and from the remaining orders, using respectively $29,17,41,11$. Indeed their norms are $29,34,41,33$ respectively. Each indicated prime occurs once, divides no exceptional order and divides none of the other norms (the remaining norms are $5,6,7,169,961$). It stays unramified in the compositum of the exceptional real fields. A quotient across orders has odd valuation at a prime detecting the chosen position and zero at a conjugate detecting its mate. Section 2.3 applies. So we can work with each pair alone. A Galois automorphism exchanging its two underlying cosine squares sends their positive logarithms $U,V$, after taking absolute values of conjugate factors and then logarithms, to $\pm V,\pm U$. Indeed the factors solve $T-T^{-1}=2\cos(\pi u)$ and the conjugate cosine may change sign. An integer relation would imply both $|a|U=|b|V$ and $|a|V=|b|U$. Because $U,V$ are positive and different, both coefficients vanish.

### 3.3. Splitting the remaining fields

Eliminate $c(1/7),c(1/30),c(7/30)$ with the three identities. Square the relation. Absent factors may be included with exponent zero.

The seventh factors belong to the real cubic subfield of $\mathbb Q(\zeta_7)$. Indeed the three radicands have the same square class already over $\mathbb Q(\zeta_{14})$ by Section 2.1 applied at denominator 7 alone. Their product is $L_7=169$, so that common class is trivial. The two remaining thirtieth factors belong to $\mathbb Q(\zeta_{60})$ by Section 3.1, as does $c(1/3)=(1+\sqrt5)/2$. The other squares are

$$
c(1/4)^2=2+\sqrt3,\qquad c(1/6)^2=(5+\sqrt{21})/2.
$$

The cubic field has trivial intersection with $\mathbb Q(\zeta_{60},\sqrt7)$ by coprime degrees. Hence the seventh product in the squared relation is rational, and is one because it is a positive algebraic unit. Each $c(u)$ is a unit by its monic quadratic with constant term $-1$ over the cyclotomic integers. An automorphism raising $\zeta_{14}$ to its ninth power sends numerator 2 to 3 and 3 to 1 up to signs on logarithms of absolute values. The original pair has decreasing positive logarithms, the image has increasing magnitudes. Thus no fixed nonzero ratio of integer coefficients can give a dependence.

Next flip $\sqrt7$ while fixing $\mathbb Q(\zeta_{60})$, possible since 7 is unramified in that field. This inverts the square at $1/6$ and forces its exponent to vanish. Now raise $\zeta_{60}$ to its 31st power. This inverts $2+\sqrt3$ and fixes $\sqrt5$. It negates the odd-index $A_j$ and thus negates the two remaining thirtieth factors by Section 3.1. Their squares stay fixed. The exponent at $1/4$ vanishes as well.

### 3.4. A quarter turn on logarithms

Set $x=\log c(11/30)$, $y=\log c(13/30)$, $z=\log c(1/3)$. The automorphism $T$ raising $\zeta_{60}$ to its seventh power acts on logarithms by taking log absolute values after conjugation. This is well defined on the rational span of these logarithms. After clearing denominators, any equality of absolute products gives a quotient equal to $\pm1$ since the elements are real, so every conjugate preserves the equality of absolute values.

We have $Tz=-z$, $Tx=\pm y$ and $Ty=\pm(x+z)$ by the images of the cosines. Also $|T(x+z)|=y+z$ and $|T(y+z)|=x$ by the other two thirtieth factors. Positivity forces $Tx=-y$ and $Ty=x+z$. Therefore

$$
T(x+z/2)=-(y+z/2),\qquad T(y+z/2)=x+z/2.
$$

The two shifted vectors are nonzero and rationally independent since a rational eigenvalue with square $-1$ is impossible. Their span is negated by $T^2$, which fixes $z$. This proves independence of $x,y,z$. The original substitutions were integral and each generator has its own eliminated coordinate with coefficient one. Theorem A follows.

### 3.5. Return to subsets

Disjoint subsets correspond to exponents in $\{-1,0,1\}$. At thirtieths the exponents in numerator order $1,7,11,13,10$ are $(a,b,-a,-b,-a-b)$. Up to reversal, the nonzero choices for $(a,b)$ are $(1,0),(0,1),(1,-1)$. The third gives

$$
c(1/30)c(13/30)=c(7/30)c(11/30).
$$

No such relation contains another proper one. The seventh relation contributes a fourth primitive identity. Any combination using both disjoint groups of indices decomposes. This is the classification in [GT, Conjecture 9].

## 4. Counting ordered tuples on rectangles

For a parameter $w>0$ write $r=(w+\sqrt{w^2+4})/2$. The polynomials $p_0=1$, $p_1=w$, $p_{b+2}=wp_{b+1}+p_b$ satisfy

$$
p_l(w)=\frac{r}{r+r^{-1}}r^l+
        \frac{r^{-1}}{r+r^{-1}}(-1/r)^l.
$$

The [classical rectangle formula](stanley.md) gives $D_k(l)=\prod_{u\in I_n}p_l(2\cos\pi u)$ with a further factor $(1+(-1)^l)/2$ if $k$ is odd. To see the specialization, put $w=2\cos(\pi j/n)$. The tridiagonal matrix with diagonal $w$ and both neighboring diagonals $\mathrm i=\sqrt{-1}$ has determinant $p_l(w)$. Pairing its eigenvalues $w+2\mathrm i\cos(\pi a/(l+1))$ at $a,l+1-a$ yields the factors $w^2+4\cos^2(\pi a/(l+1))$ of the Kasteleyn and Temperley–Fisher product. For odd $l$ and even $k$ the unpaired factors have product one by the determinant of the even path adjacency matrix, of absolute value one. Interchanging the axes handles odd $k$ and even $l$ in the same product. Odd area is impossible.

In particular every exponential term has positive weight. The same holds after raising the sequence pointwise to a positive integer power. The minimum order is the number of distinct bases, because each contributes a distinct simple pole after equal bases are combined. This also gives the rational recurrence order, since the sequence is rational and matrix ranks over $\mathbb Q$ agree with those over $\mathbb C$.

In $t$ copies each index supplies a count $a$ of positive choices between zero and $t$. Its resulting base is $(-1)^{t-a}c(u)^{2a-t}$. If $n$ is even there is an independent overall sign, counted once, as the parity factor is idempotent. Two absolute products agree precisely when the difference of their count vectors is a relation from Theorem A.

At sevenths, points of $[0,t]^3$ with integer coordinates on each line of step $(1,-1,-1)$ are consecutive. If the overall sign is available, count the first point on each line. Precisely $t^3$ points have a predecessor. Without that sign, one step reverses sign and two steps preserve it. Count the first point for each parity, excluding the $(t-1)^3$ points with a predecessor two steps back.

At thirtieths, including thirds, record $(a+c,b+d,a+b+e)$ from five counts in the numerator order above. For $i=a+c$, the possible $a$ form an integer interval of width $w_i=\min(i,2t-i)$. The analogous statement holds for $j=b+d$. Thus there are $w_i+w_j+t+1$ possible third coordinates. Summing and using $\sum_{i=0}^{2t}w_i=t^2$ gives

$$
(t+1)(2t+1)^2+2(2t+1)t^2=(2t+1)(4t^2+3t+1).
$$

The remaining counts are independent. This proves Theorem B. At $t=1$ we obtain

$$
2^{\lceil k/2\rceil}(7/8)^{[14\mid n]}(3/4)^{[30\mid n]}.
$$

Thus the proposed answer to [GT, Conjecture 10] is affirmative. Exactly 189 of every 210 widths have simple roots. At $t=2$, width six already has a reduction. There are 26 distinct bases instead of 27 because two steps along the seventh relation become possible.

## 5. Odd cylinders

Embed the graph as $2l$ concentric $m$-cycles. Orient the innermost cycle clockwise, alternate the direction on successive cycles, and direct all radial edges outward. Each quadrilateral has an odd number of clockwise edges, as does the bounded central face since $m$ is odd. By the planar Kasteleyn orientation theorem the count is the absolute Pfaffian of the skew adjacency matrix. The empty case is immediate, so suppose $l>0$.

Let $J$ be the consistently oriented skew adjacency of the $m$-cycle, $H$ that of the forward path on $2l$ vertices and $E=\operatorname{diag}(1,-1,\ldots,1,-1)$. In a suitable vertex order the matrix is

$$
J\otimes E+I\otimes H.
$$

Diagonalize the cycle by Fourier modes. Its eigenvalues are $i w_j$ with $w_j=2\sin(2\pi j/m)$, up to the common orientation convention. The path block is $H+i w_j E$. Its leading minors satisfy $b_0=1$, $b_1=i w_j$ and

$$
b_a=(-1)^{a-1}i w_j b_{a-1}+b_{a-2}.
$$

Consequently $b_a=p_a(w_j)$ for even $a$ and $b_a=i p_a(w_j)$ for odd $a$. The zero mode contributes one. Opposite modes have the same positive determinant, so taking the square root yields

$$
Z_m(l)=\prod_{j=1}^{(m-1)/2}p_{2l}(w_j)
=\prod_{\substack{1\le a<m\\ a\ {\rm odd}}}p_{2l}(2\cos(\pi a/(2m))).
$$

Indeed the integers $a=|m-4j|$ are distinct odd integers in the stated range. Splitting even and odd indices in the rectangle formula also gives $Z_m(l)D_{m-1}(2l)=D_{2m-1}(2l)$.

As a function of $l$, every mode now has two positive bases $c^2,c^{-2}$ with positive weights. Theorem A restricts to this subset of $I_{2m}$. Every reduced denominator here is even, excluding sevenths and thirds. The four odd thirtieth numerators are available exactly when $15\mid m$, since then $m/15$ is odd. Setting the exponent of $1/3$ to zero leaves the single relation with step $(1,-1,-1,1)$ on those four coordinates. In the integer box $[0,t]^4$ exactly $t^4$ points have a predecessor. The same counting argument proves C. If all lengths are included, inserting zero at odd lengths doubles the order by replacing each positive base by its two signed square roots.

For $m=15$ and $t=1$ the order is $2^3(16-1)=120$, as reported by Perepechko [OEIS A028486]. At $m=45$ this predicts $15\cdot 2^{18}=3{,}932{,}160$ for even lengths. No assertion about even circumferences is made here.

## 6. Reproduction and limits

Run `python3 dominoes/check-manuscript.py` from the repository root to compile the third checker from source and replay all ten computations below. The [driver](check-manuscript.py) compares the output to the [recorded transcript](manuscript-output.json), ignoring whitespace. This checks reproducibility. Mathematical review must also check that every necessary case enters the searches. See the [earlier checklist](all-widths.md#reproduce-the-computation). The bounded exponent test in `orders.js` gives an independent check on the last step for subsets. Section 3 replaces that step for arbitrary powers. The [audit](audit.md) records tests and corrections. No formal proof or external review is claimed.

Both the driver and the individual commands use Node.js 18 or newer and GNU C++17. To run the programs separately, start at the repository root and check each exit status and the survivor columns.

```sh
cd dominoes
node directions.js
node audit-paths.js
node ambiguity.js
node audit-ambiguity.js
node separate.js
node audit-separate.js
node verify53.js
node replay53.js
g++ -O3 -std=c++17 cyclo-check.cpp -o cyclo-check
./cyclo-check
node moments.js
```

The [last program](moments.js) builds the board counts directly by recording occupied cells on the frontier between successive columns. For cylinders it considers every edge of the cycle in turn and then complements the occupied set. Its rank calculation uses the Hankel matrix $(a_{i+j})_{0\le i,j<d}$ modulo the prime 1,000,003. A nonzero minor proves a lower bound in characteristic zero. The known identities give the matching upper bounds in these examples without relying on the full exclusion argument.

| Board | Power | Observed rank |
|---|---:|---:|
| Width 6 | 1, 2, 3, 4, 5 | 8, 26, 56, 98, 152 |
| Width 13 | 1, 2 | 112, 1,026 |
| Cylinder circumference 3, 5, 7, 9, 11, 13, 15 | 1 | 2, 4, 8, 16, 32, 64, 120 |

The thirtieth block is also checked by direct enumeration of five counts for $1\le t\le12$. These examples test the formulas, and do not establish them in general. A general proof for Sylvester–Pell squares or irreducibility of Stanley's polynomial is outside this argument.

## References and provenance

* [GT] X. Guo and Z. Tao, [Counterexamples to Stanley's conjecture on dimer coverings](https://arxiv.org/abs/2605.28195v1), arXiv:2605.28195v1, 2026. In particular Theorem 4, Remark 5 and Conjectures 9 and 10.
* R. P. Stanley, [On dimer coverings of rectangles of fixed width](https://doi.org/10.1016/0166-218X%2885%2990042-3), Discrete Applied Mathematics 12 (1985), 81–87.
* P. W. Kasteleyn, The statistics of dimers on a lattice I, Physica 27 (1961), 1209–1225. H. N. V. Temperley and M. E. Fisher, Dimer problem in statistical mechanics — an exact result, Philosophical Magazine 6 (1961), 1061–1063. For the planar orientation theorem see also P. W. Kasteleyn, Graph theory and crystal physics, in Graph Theory and Theoretical Physics (1967).
* S. Perepechko, [comment on OEIS A028486](https://oeis.org/A028486), 28 April 2015. The entry cites A. M. Karavaev and S. N. Perepechko, [Dimer problem on cylinders: recurrences and generating functions](https://www.mathnet.ru/eng/mm3533), 2014. We have not inspected that paper.
* [October 2026 discussion of square classes](https://github.com/the-omega-institute/trureturing/issues/22892#issuecomment-6456230338) and [December 2026 fixed-support draft S1478](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/algebra-and-coding/s1478-stanley-dimer-prime-support/PROOF.md). These are online research notes. See the [literature comparison](priority.md) for limitations and related calculations.

The proof and computational specifications are integrated here. Outside mathematical and computational review, inspection of the primary cylinder literature and a current check for related work remain pending. No claim of priority is made here.
