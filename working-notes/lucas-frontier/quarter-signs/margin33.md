# A bounded twist, one prime that reads all real signs, and the degree of the resulting curve

[Exact layer](audit27.md) · [Determinant comparison](joint32.md) · [Lean reductions](Margin33.lean)

**Two paper results for every index $n>30$, without any quadratic splitting condition.** Put $d=\varphi(n)/2\ge6$. We allow either sign of the discriminant and every correction.

* There is a positive-density set of rational primes such that at a failure, divisibility of $Q$ by one of them forces **all** real signs of the last layer's linear factors to be positive. A second prime in the same set can force a different sign pattern. This gives a uniform two-congruence criterion sufficient for an odd-multiplicity witness. The congruences can pass every specified finite list of ordinary local square tests on the last layer, **including at both detecting primes**.
* The number of failures in the integer coefficient box $|P|\le2H,\ |Q|\le H^2$, $H\ge2$, is at most
$$
 n^{O(d)} (H^{4/2^d}+d\log(2n))\log(2nH).
$$
In particular the exponent of $H$ is at most $1/16$ at **all** these indices. This costs a large index-dependent prefactor. The earlier [polynomial dependence on the index](joint32.md) is preferable in many height ranges.

Both arguments use the exact square equation to obtain $d$ simultaneous square equations. The positive degree margin $d-4\ge2$ enters through the exponent $4/2^d$ and the availability of several distinct sign chambers. This method does not establish emptiness.

## The half ideal with balanced radii

Let $\zeta$ have order $n$, $s=2+\zeta+\zeta^{-1}$, $K=\mathbb Q(s)$, and write $s_i$ for its conjugates. Define $A=P^2-sQ$ and $F=N_{K/\mathbb Q}(A)$. At every rational prime dividing $F$, the reduction of $s$ must be $P^2/Q$, since such a prime misses $Q$. By $\mathcal O_K=\mathbb Z[s]$ this picks a single prime ideal of residue degree one with valuation equal to the rational norm valuation. In a failure $|F|=g m^2$, where $g=\gcd(n,|F|)$ is one or a prime and $m$ is prime to $n$. It follows that
$$
 (A)=I^2\mathfrak c,\qquad N\mathfrak c=g,\qquad N(I\mathfrak c)=\sqrt{g|F|}.
$$
No principality assumption on $I$ is required.

Write $a_i$ for the real embeddings of $A$. By the cyclotomic discriminant formula and the relative discriminant formula, $|\operatorname{disc}K|\le n^d$. Apply Minkowski's convex body theorem to $I\mathfrak c$ in all $d$ real embeddings with radii $\sqrt{2n^2|a_i|}$. The product of the radii is $(2n^2)^{d/2}\sqrt{|F|}$, strictly greater than the covolume $\sqrt{|\operatorname{disc}K|}\sqrt{g|F|}$. Thus some nonzero $x\in I\mathfrak c$ gives
$$
 x^2=zA,\qquad z\in\mathcal O_K,\qquad 0<|z_i|\le2n^2
$$
at every embedding. Indeed $(I\mathfrak c)^2=(A)\mathfrak c$ gives integrality. This choice of radii works even if one real factor nearly vanishes. The sign of $z_i$ is the sign of $a_i$. In the box, $|x_i|\le4nH$.

The list $\mathcal Z$ of all nonzero algebraic integers of $K$ with these bounds is Galois stable and has cardinality at most $(4n^2+1)^d$. Distinct integers have distance at least one in the maximum norm, by the norm of their difference. Pack open cubes of side one. The list can be enumerated in the power basis by inverting the embedding matrix.

## A single prime detects an entire sign vector

Take any fixed rational number $t=u/v$, $v>0$, with $1-s_i t\ne0$. In a fixed embedding into $\mathbb C$ form
$$
 E=K\left(\zeta,\sqrt z\ (z\in\mathcal Z),\sqrt{1-s_i t}\ (1\le i\le d)\right).
$$
This is a finite Galois extension of $\mathbb Q$. By Chebotarev the set $\mathcal D$ of primes with Frobenius conjugate to complex conjugation has positive natural density among primes. Remove the finite set dividing $2nv$, the norms of the $z$ or the nonzero norm of $v-su$. A detector prime splits completely in $K$ and is $-1\bmod n$. This last congruence alone is not sufficient.

At any detector $p$ choose a prime of $E$ with Frobenius exactly complex conjugation. At its restriction to $K$ the residue field is $\mathbb F_p$. For **every** $b$ among the displayed radicands, Frobenius fixes $\sqrt b$ precisely when $b>0$. Reduction of the two roots stays distinct. Hence the quadratic character of the residue of $b$ equals its real sign, simultaneously for the entire list, including all conjugates.

Suppose a failure has $p\mid Q$. At this prime $P$ is a unit and $x_i^2\equiv z_i P^2$ for each conjugate. All $z_i$ must be positive. If instead a detector $\ell$ divides $vQ-uP^2$, then $P$ is again a unit, and
$$
 x_i^2\equiv z_i P^2(1-s_i t)\pmod\ell .
$$
Consequently $\operatorname{sign} a_i=\operatorname{sign}(1-s_i t)$ for all $i$. In particular:

**Choose $t$ strictly between the second and third smallest numbers $1/s_i$. For any two distinct primes $p,\ell$ from $\mathcal D$, every admissible pair with**
$$
                   p\mid Q,\qquad \ell\mid vQ-uP^2
$$
**has an odd-multiplicity primitive prime at $n$.** Indeed the first prescription forces no negative factors, and the second forces exactly two. There is no upper bound on the coefficients. More generally every actual failure has a positive-density set of primes excluded from at least one of the two displayed displacements. There is no claim about the least detector or one set of primes working at all indices.

This rules out pairs where even imposing ordinary scalar squareness at every detector being used would miss the obstruction. The norm of $1-st$ is positive. At $\ell$ the same Frobenius calculation gives a quadratic residue for this norm, by multiplying the individual signs. At $p$ the scalar $F$ reduces to $P^{2d}$. For any additional finite list of primes, impose $Q\equiv0$ modulo each except $\ell$, also modulo $8n$ and $p$, and impose $Q\equiv t\bmod\ell$. Choose any positive solution and $P=1+k\ell Q$ with $k$ sufficiently large. The coefficients are coprime, with positive discriminant and correction one. The scalar $F$ is a positive unit square in every specified local field by Hensel and the criterion modulo eight. Nevertheless the simultaneous equations are impossible. All the assertions about detectors use Chebotarev on paper.

## Counting the simultaneous conditions

Fix $z$ and one choice of $x$ for each normalized failure using it. For each $\sigma_i\in\operatorname{Gal}(K/\mathbb Q)$ the coordinates $x_i=\sigma_i x$ satisfy
$$
 x_i^2=z_i(P^2-s_iQ).
$$
Over an algebraic closure, with $t'=Q/P^2$, the functions $\sqrt{z_i(1-s_it')}$ are independent square roots since each has a distinct simple zero. Thus the $2^d$ subset products are independent over $\overline{\mathbb Q}(t')$.

Set $M=\lceil 10d\log(2nH)\rceil$. At each chosen point take columns
$$
 Q^j P^{M-2j-|S|}\prod_{i\in S}x_i,\qquad
 S\subseteq\{1,\ldots,d\},\quad 0\le2j\le M-|S|.
$$
The entries are algebraic integers of absolute value at most $(2H)^M(2n)^d$ at every embedding. The number of columns satisfies
$$
 2^{d-1}(M-d/2)\le N\le2^{d-1}(M+2).
$$

Choose a prime $p\nmid 2n N_{K/\mathbb Q}(z)$ with
$$
 C H^{4/2^d}<p\ll H^{4/2^d}+d\log(2n)
$$
for a sufficiently large absolute $C$. This follows from Chebyshev's estimates since the logarithmic weight of the excluded primes is $O(d\log(2n))$. The prime is unramified in $K$ and need not split. In the residue field at any one chosen place all $s_i$ are distinct and nonzero by preservation of the order of $\zeta$.

For $p\nmid P$ scale the projective coordinates $(P,Q,x_i)$ by $(\lambda,\lambda^2,\lambda)$ with $\lambda=1/P$. Partition by $Q/P^2\bmod p$ and all residues of $x_i/P$ at the chosen place. This gives at most $p2^d$ classes. For $p\mid P$ one has $p\nmid Q$. Scale instead by a $p$-adic unit $\lambda\in\mathbb Z_p^\times$ with $\lambda^2Q=\nu$, choosing $\nu$ from $1$ and a fixed unit nonsquare. Partition by $\nu$ and all residues of $\lambda x_i$. There are at most $2^{d+1}$ such classes. Agreement at the chosen place implies agreement at every place above $p$ since the full tuple includes every conjugate, and $\lambda$ lies in the rational local field.

In each class and completion the scaled columns are integral power series about one member in a parameter in the ideal generated by $p$. In the first chart take the displacement of $t'$ if all root coordinates are units. If a root coordinate vanishes modulo $p$, only one does. Use its displacement instead, solve linearly for $t'$ from its square, and solve for the other roots. In the second chart all roots are units and the parameter is the displacement of $\lambda P$. The unit derivatives give integral series by Hensel. Scaling multiplies each row by a unit.

Every $N$ by $N$ determinant within a class therefore has valuation at least $N(N-1)/2$ at **every** place over $p$. Indeed in the expansion by power-series exponents a repeated exponent kills a term, while distinct exponents sum to at least that much. If nonzero, its absolute norm would be at least $p^{dN(N-1)/2}$. The upper bound is
$$
 \left(N!\left((2H)^M(2n)^d\right)^N\right)^d.
$$
The logarithm of the latter divided by $dN(N-1)/2$ is at most $(4/2^d)\log H+O(1)$, by the lower bound on $N$ and the choice of $M$. Thus the determinant vanishes.

If a class has at least $N$ members there is a nontrivial column relation over $K$. Divide by $P^M$ and multiply all $2^d$ sign conjugates of the resulting relation. This gives a **nonzero** polynomial in $t'$ by independence of the radicals. The degree is at most $2^{d-1}M$ by the weights. Hence there are $O(2^d M)$ distinct ratios in any class, also true for smaller classes. Coprimality determines the pair up to the sign of $P$. Multiplying by the class and twist counts proves the announced bound.

The dependence on $n$ here is large. This determinant counts rational points on a fixed twist at a time and permits an isolated failure. For a concrete candidate the detector congruences, when available, give an actual exclusion rather than a count.

## Verification boundary

[Margin33.lean](Margin33.lean) checks the half-ideal divisibility, the radius implication at one embedding and the square-class transfer in a residue field together with the two-place contradiction (multiply by $v^2$ to use $R=v,S=uv$). The number-field constructions, finite twist list, Chebotarev argument and determinant count are paper proofs.
