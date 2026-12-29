# Almost every tuple of primes works at every exponent vector

**Proof draft for external review.** Fix a coprime nondegenerate Lucas sequence with complex roots,
$$
 U_0=0,\quad U_1=1,\quad U_{j+2}=P U_{j+1}-Q U_j,\qquad P^2<4Q.
$$
A witness at $n$ is a prime outside $P^2-4Q$ first dividing the sequence at $n$ and occurring there with odd valuation.

**Proposed theorem.** Fix any positive integers $M,r$. There is a constant $c=c(M,r)>0$ such that all but
$$
 O_{P,Q,M,r}(X^{r-c})
$$
ordered tuples of distinct primes $p_1,\ldots,p_r\le X$ have the following property. **Every** index
$$
 n=M p_1^{a_1}\cdots p_r^{a_r},\qquad a_i\ge1,
$$
has a witness. The witness can change with the exponents. The same assertion holds for the Lehmer sequences specified below. Any fixed finite list of multipliers works simultaneously. A [further draft](growing-cube.md) allows the list and the dimension to grow.

Thus, for example, almost every pair of primes through the **same** bound works at every $p^a q^b$ with $a,b\ge1$. This reverses the order of choosing the primes and exponents in [the earlier estimate](power-box.md). That estimate also works for real roots and has other advantages. Here we allow arbitrary exponents even after the primes have been chosen.

This leaves [Granville’s question, §7](https://arxiv.org/abs/1212.6306) open. He asks for every sufficiently large index of each fixed non-periodic Lucas sequence. The exceptional tuples here could include infinitely many primes. There is no assertion about the density among all integer indices, or about a multiplier chosen in response to the primes.

## The idea in two dimensions

At a suitable test prime $d$ we have a sign table $F$ on nonzero residues with $F(-z)=-F(z)$. At one prime this already excludes one of each pair of opposite residues. At two primes the sign to test is
$$
 B(x,y)=\prod_{i=a-1,a}\prod_{j=b-1,b} F(x^i y^j).
$$
Negating $x$ changes two factors, so nothing happens. Instead choose $t$ with $t^2=-1$ modulo $d$. Multiply the answers at $(x,y),(tx,y),(x,ty),(tx,ty)$. For the corner $(i,j)$ we have the four arguments $z,t^i z,t^j z,t^{i+j}z$ with $z=x^iy^j$. If either exponent is even their signs multiply to $+1$. If both are odd the product is $-1$. Exactly one corner has both exponents odd. Thus **the four answers multiply to $-1$**, whatever the exponents and whatever the other entries of the sign table.

![With d equal to 17, multiplying either coordinate by 13 generates four sign tests whose product is negative.](rotation-cube.svg)

Here $P=1,Q=2$, $U_{17}=271$, $t=13$ and $(a,b)=(2,1)$. The displayed numbers are residue classes. The four answers exclude at least one pair for either required sign. The same principle works in any fixed number of dimensions.

## 1. A single factor supplies the sign table

Use the [Lehmer conventions](tower-signs.md#1-why-the-quotient-suffices). Thus $A=(\alpha+\beta)^2$ and $Q=\alpha\beta$ are coprime integers, $0<A<4Q$ and $g=\alpha/\beta=e^{2i\theta}$ has infinite order. Take $0<\theta<\pi/2$. Put $\Delta=A-4Q$. For Lucas sequences $A=P^2$ and changing the sign of $P$ does not affect valuations.

Write $N=\prod_i p_i^{a_i}$, $n=MN$. We first remove tuples having any $p_i\le\sqrt X$, or $p_i\mid p_j\pm1$ for any distinct coordinates. They cost $O_r(X^{r-1/2}+X^{r-1}\log X)$, omitting the second term when $r=1$. For the divisibility condition, sum $2(X/p_i+1)$ over $p_i$, then allow the other coordinates freely. Take $X$ sufficiently large in terms of all fixed data.

The integer $C_n=\Phi_n(\alpha,\beta)$ is nonzero by nontorsion and integral by symmetry and even degree. At a divisor prime $\ell$, the roots are units since $\ell\mid Q$ would make exactly one root zero after reduction. The order of $g$ is $n/\ell^{v_\ell(n)}$ by cyclotomic reduction. It divides $\ell\pm1$ since $g+g^{-1}=A/Q-2$. This excludes $\ell\mid M$ by size, and excludes $\ell=p_i$ by the removed progressions if $r\ge2$. If $r=1$, order $M$ at $p_1$ is impossible for large $p_1$, since $g^M-1$ is fixed and nonzero. Hence the order is $n>2$. This excludes $A\Delta$, makes the normalizing denominators units and gives first appearance. All proper divisor factors are units, so the valuation in the term equals that in $C_n$. Failure therefore implies $C_n=\pm y^2$.

**Why use one factor?** For $M=1$ the next argument just uses the [ordinary Jacobi table](tower-subgroup.md#1-opposite-residues). For general $M$ a product over all primitive $M$th roots can erase the sign. We keep a single root $\zeta$ of order $M$. Let
$$
 E=\mathbb Q(g,\zeta),\qquad K=E^+,\qquad h=g\zeta,\qquad
 G_N=h^{-\varphi(N)/2}\Phi_N(h).
$$
The element $G_N$ belongs to $K$ by inversion symmetry. Fix a finite set $S$ of places of $K$ containing those over $2MQ A\Delta$. Outside $S$, both $h$ and $g$ are units in every extension. Whenever $G_N$ has positive valuation there, it has the same valuation as $C_n$. Indeed up to a root of unity
$$
 \Phi_{MN}(g)=\prod_{\operatorname{ord}(\zeta')=M}\Phi_N(g\zeta').
$$
This follows from the orders of the roots since $(M,N)=1$. At a given place at most one factor can vanish. The ratio of two vanishing arguments would have order dividing $N$ after reduction, whereas it retains its original order dividing $M$ and greater than one. The powers of $\beta,h$ are units. The comparison can be made in a common extension and then descends by dividing both valuations by the same ramification index.

Consequently at failure all valuations of $G_N$ outside $S$ are even. There is a **fixed finite list** of $\lambda\in K^\times$ such that
$$
 G_N=\lambda z^2,\qquad z\in K^\times. \tag{1}
$$
Indeed the principal fractional ideal in the ring of $S$-integers is a square. Its square root has class of order dividing two. Choose a representative ideal of each such class and a generator of its square. After dividing by that generator and a principal square there is only an $S$-unit left, and the $S$-units modulo squares form a finite group. Enlarge $S$ by the supports of this list.

For odd $j>0$ define
$$
 R_j=h^{-(j-1)/2}(1+h+\cdots+h^{j-1}),\qquad
 Z_j=Q^{(j-1)/2}R_j .
$$
These elements are real. The sequence $Z_1,Z_3,\ldots$ starts at $1,Q+T$ and satisfies $Z_{j+4}=T Z_{j+2}-Q^2 Z_j$, where $T=Q(h+h^{-1})$ is integral. Indeed $Qg,Qg^{-1}$ solve $X^2-(A-2Q)X+Q^2=0$. Above a prime of $Q$ exactly one of them is a unit, so $T$ and every $Z_j$ are units there.

At a sufficiently large prime $d$, the principal ideal $(Z_d)$ avoids $S$. Away from $Q$ a zero requires reduced order $d$ for $h$ or order one in characteristic $d$, both impossible at fixed places for large $d$. Call $d$ usable if
$$
 |D_d|\equiv3\bmod4,\qquad D_d=N_{K/\mathbb Q}(Z_d).
$$
Let $\chi_d$ be the product of the quadratic characters of the residue fields at places dividing $(Z_d)$, with their ideal multiplicities. The absolute norm condition gives $\chi_d(-1)=-1$ by multiplying the field sizes modulo four. For each nonzero residue $x\bmod d$, take a positive odd lift $j$ and put $F_d(x)=\chi_d(R_j)$. Since $h^d=1$ and $1+\cdots+h^{d-1}=0$ at these places, $R_j$ is periodic modulo $2d$ there and $R_{2d-j}=-R_j$ for $0<j<2d$. It is a unit for $d\nmid j$ by the same order calculation. This proves
$$
 F_d(-x)=-F_d(x),\qquad F_d(x)\in\{1,-1\}.
$$

For $d\nmid N$ all the $R_j$ with $j\mid N$ are units at these tests. Möbius inversion gives $G_N=\prod_{j\mid N}R_j^{\mu(N/j)}$ since $N>1$. Thus (1) forces
$$
 B_d(x)=\prod_{b_i\in\{a_i-1,a_i\}}
 F_d\!\left(\prod_i x_i^{b_i}\right)=\chi_d(\lambda),
 \qquad x_i=p_i\bmod d. \tag{2}
$$
Inverses of signs equal the signs themselves. One choice of $\lambda$ must work at every test.

## 2. The rotation identity

Choose a power $W=2^k\ge r$, for instance the least such power. Write $W=w_1+\cdots+w_r$ with each $w_i$ a power of two by repeatedly splitting a summand into two equal parts. At $d\equiv1\bmod 2W$ take an element $t$ of order $2W$. For any nonzero residue tuple $x$,
$$
 \prod_{\epsilon\in\{0,1\}^r}
 B_d\big((x_i t^{w_i\epsilon_i})_i\big)=-1. \tag{3}
$$
To see this, write signs as bits in $\mathbb F_2$. For each corner $b$ in (2) write $f_b(j)$ for the bit of $F_d(t^j\prod_i x_i^{b_i})$. We have $f_b(j+W)+f_b(j)=1$ since $t^W=-1$. If $T$ now denotes translation by one on bit sequences, the contribution of this corner to the bit of (3) is
$$
 \left[\prod_i(1+T^{w_i b_i}) f_b\right](0).
$$
Factor each operator into $(1+T)^{w_i}$ times $1+T^{w_i}+\cdots+T^{(b_i-1)w_i}$, taking an empty sum for $b_i=0$. This uses characteristic two and the choice of dyadic weights. The first factors multiply to $(1+T)^W=1+T^W$, which sends $f_b$ to the constant one. The remaining factors give the constant $\prod_i b_i$ modulo two. Summing over corners gives one, since exactly one corner has every exponent odd. This proves (3).

Each of the $2^r$ rotations permutes the residue tuples. Since their answers include both signs, at least a fraction $2^{-r}$ of all nonzero tuples contradict (2) for either prescribed sign. The case $r=1$ has $W=1$ and recovers opposite residues.

[RotationCube.lean](RotationCube.lean) checks the finite-difference argument through the sum over all corners, allowing a separate arbitrary bit sequence at each corner subject to the displayed shift rule.

## 3. Finding enough primes with a common period

The recurrence in §1 gives eventual periodicity of $Z_d$ modulo $4\mathcal O_K$ on odd indices, hence of $D_d$ modulo four by the determinant formula. The field $E$ is the compositum of an imaginary quadratic and a cyclotomic field. Each real embedding of $K$ lifts uniquely to an automorphism of $E$ fixing $g$, since complex conjugation exchanges the two lifts. They send $\zeta$ to distinct $\zeta^u$ with $u$ in a nonempty set $I$ of units modulo $M$ (take $I=\{0\}$ for $M=1$). With $\zeta=e^{2\pi i/M}$ we have
$$
 \operatorname{sgn}D_d
 =\operatorname{sgn}\prod_{u\in I}
 \frac{\sin(d\theta+\pi du/M)}{\sin(\theta+\pi u/M)}.
$$
Restrict $d$ to the class one modulo a common multiple of $2W,2M$ and the eventual period. Then $D_d\bmod4$ is fixed and odd for large primes. As a function of $d\theta\bmod2\pi$ the numerator product has distinct simple zeros, so either sign occurs on an interval. Vinogradov’s theorem on irrational multiples of primes, with the fixed progression selected by additive characters, gives a positive proportion of usable primes there. In fact the lower proportion among **all** primes can be taken to depend only on $M,r$. The norm period could depend on the sequence, so to see this last uniformity, use **every** reduced class of the common modulus lying over one modulo $2W$. Each has a usable interval of relative length at least $1/(2M)$ by the grid of zeros. The sum of their progression densities is $1/\varphi(2W)$.

Set
$$
 Y=(\log X)^{1+\delta},\qquad H=\lfloor Y^{1-2\delta}\rfloor,\qquad L=H!
$$
for a sufficiently small $\delta=\delta(M,r)>0$. The [shifted-prime estimate, §3](tower-subgroup.md#3-many-test-primes-share-one-period) bounds the number of primes $Y/2<d\le Y$ with $d-1\nmid L$ by $O((\delta+o(1))Y/\log Y)$ with absolute constant. In brief, a prime power dividing $d-1$ must exceed $H$. Higher powers cost $o(Y/\log Y)$ by a convergent tail. Writing $d=bq+1$ with $q>H$ prime leaves $b\le Y/H$ and the upper sieve for the two primes costs $O(Y/(\varphi(b)\log^2 Y))$ for each $b$. Thus at least $D\gg_{M,r}Y/\log Y$ usable primes remain with $d\equiv1\bmod2W$ and $d-1\mid L$.

This controls infinitely many choices of exponents. At each remaining prime $d$, (2) only sees $a_i\bmod L$. Also $\log L\le H\log H=o(\log X)$. So even taking all $L^r$ exponent classes and all the fixed choices of $\lambda$ costs just $X^{o(1)}$.

## 4. A counting argument using small products of tests

Fix those choices. For each of the $D$ tests let $I_d$ be the indicator of a contradiction, declaring any tuple with a zero coordinate modulo $d$ excluded too. This loses no candidate since $p_i>\sqrt X$. Its mean $\mu_d$ on uniform residue tuples is at least $\eta=2^{-r}$. A tuple that passes every test satisfies
$$
 \left|\sum_d(I_d-\mu_d)\right|\ge\eta D.
$$

First choose independent uniform residue tuples at the different primes. For the centered sum $S$ the moment of order $2m$ is at most $2m!(2D)^m$. Indeed a centered variable in $[-1,1]$ has exponential moment at most $\cosh u\le e^{u^2/2}$ by convexity. Multiplication and optimization give $\Pr(|S|\ge z)\le 2e^{-z^2/(2D)}$, and integration gives the bound.

Now choose an integer tuple uniformly in $[1,X]^r$. In the expansion of $S^{2m}$ each summand is bounded by one and only depends on residues modulo a product of at most $2m$ distinct test primes. This product is at most $Y^{2m}$. By counting one coordinate at a time, the discrepancy of its expectation from the independent model is $O_r(Y^{2m}/X)$, using the Chinese remainder theorem. There are $D^{2m}$ summands. Hence the fraction passing all tests is at most
$$
 2\left(\frac{2m}{\eta^2 D}\right)^m+
 O_r\left(\frac{Y^{2m}}{\eta^{2m}X}\right).
$$
With $m=\lfloor\log X/(4\log Y)\rfloor$ the second term is $X^{-1/2+o(1)}$, and the first is at most $X^{-\delta/(4(1+\delta))+o(1)}$. This bounds the number of survivors even among all integer tuples. Summing over choices from §3 and restoring the discarded tuples proves the theorem, for example with $c=\delta/(8(1+\delta))$. Dividing by the count of ordered distinct prime tuples gives relative density zero for the exceptions.

## Verification and provenance

* [Lean 4.24.0](RotationCube.lean) checks §2 in bits. The [group formulation](RotationTable.lean) checks the product identity for the actual rotated inputs, their count and the existence of a contradiction for either prescribed bit. It takes the sign reversal and the dyadic weights as hypotheses. The counting argument for the fraction excluded is on paper. The [axiom output](rotation-cube-lean.txt) records all six declarations. With the [project dependencies](../../lean/README.md) installed, run the following from this folder.

~~~sh
set -o pipefail
bash verify_rotation.sh | diff - rotation-cube-lean.txt
~~~

* Run [audit_cube.py](audit_cube.py) with Python 3.10+ and SymPy. It checks 210 arbitrary sign tables through seven dimensions, 1,908 recurrence cubes, and 3,961 comparisons with independently divided integer cyclotomic factors for $M=1$. Here the factor $Q^{\varphi(N)/2}$ in the integer normalization is a square for $r\ge2$.
* [audit-field.py](audit-field.py) uses resultants and trace recurrences to compare 576 full norm products and 1,889 opposite-lift identities, including reducible trace polynomials. These finite checks and the Lean file leave the arithmetic reduction, prime distribution and counting argument on paper.

For finiteness of the ideal class group and the $S$-unit theorem see J. Neukirch, *Algebraic Number Theory*, and E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*. For prime equidistribution and sieve background see H. Davenport, *Multiplicative Number Theory*, third edition revised by H. L. Montgomery, and H. Iwaniec and E. Kowalski, *Analytic Number Theory*. The proposed contribution is the combination of the one-factor test, the rotation identity and the shared exponent period. Independent review and a search for prior results are still needed.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, formalization, checks and exposition.
