# Six symmetries suffice for the two-interval test

**Proof draft for independent review.** Write $v>65536$ for a prime, $h=(v-1)/2$, $G=\mathbb F_v^\times/\{\pm1\}$. Let $f_j$ be the indicator of the first $j$ opposite pairs for $0\le j\le h$. Work in characteristic two. For $r\in\mathbb F_v^\times$ set
$$
                 F(x)=f_D(x)+f_L(x/r).
$$
Assume that $F$ is invariant under a subgroup $H\le G$ of order $s$. Suppose also that for $B(x)=[v/3<(x\bmod v)<2v/3]$ the sum
$$
                        \sum_{x\in G} F(x)B(ax)
$$
is independent of $a\in G$.

**Claim.** $F$ is constant if $s\ge3$, or if $s=2$ and $r^2\not\equiv-1\bmod v$. The first condition means six symmetries on the full group of nonzero residues, counting signs. In the exceptional case $s=2$, $r^2=-1$, every choice $D=L$ has the required symmetry, so the symmetry alone cannot suffice.

**Lucas application.** In [the two-prime table](two-prime-map.md), for the prime $v$ being tested and $r$ the other prime modulo $v$, replace the sufficient period condition $(v-1)/t_v\ge64$ by
$$
 \frac{v-1}{t_v}\ge6
 \quad\text{or}\quad
 \left(\frac{v-1}{t_v}=4\text{ and }r^2\ne-1\bmod v\right)
 \qquad(v>65536).
$$
The other size, residue and coefficient hypotheses of each row remain in force.
Indeed the [period calculation](sparse-steps.md#2-the-period-from-a-single-prime) gives invariance under the class of $g^{t_v}$ for a primitive root $g$, of order $h/t_v$. The lower unit of multiplier 3 gives the displayed constant-sum condition. The old valuation bit, if present, adds a constant which has no effect on either hypothesis. Once $F$ is constant the primitive-root signature determines its value as before. This works in the [even case](full-quarter.md) as well. The test still has no force when $t_v=h$.

![The exceptional direction 12 at the prime 29.](six-symmetries.svg)

## 1. Avoiding coincidences

Write $[a]$ for a class in $G$. Suppose $s\ge4$ and $[r]\notin T=\{[1],[2],[1/2]\}$. Choose $w$ with
$$
                 [w]\in H\setminus(T\cup[r]T\cup[r]^{-1}T).
$$
For $s\ge10$ there are at most nine forbidden classes. For $4\le s\le9$ we have $[2]\notin H$ as $v>2^s+1$. Thus each of the last two sets meets $H$ at most twice, and the first just once. For $s=4,5$ each meets $H$ at most once since $v>4^s+1$ gives $[4]\notin H$ as well. This proves existence. The four steps $1,r,w,wr$ are now distinct up to sign and no one is twice another up to sign.

The remaining task is to show that four intervals with these steps cannot sum to zero unless every one is constant. The reason is that in a suitable Laurent polynomial identity, both a pole and a first nonzero exponent could only cancel at a coincidence of precisely those types.

## 2. Lifting four fractions

For any nonidentity $v$th root $X$ in the algebraic closure of the binary field, put $R(A,B)=(X^A+X^{-A})/(X^B+X^{-B})$. Summing $F(x)+F(x/w)$ against $X^{2x}$ gives
$$
 R(U,1)+R(V,r)+R(wU,w)+R(wV,wr)=0,\qquad U=2D+1,\quad V=r(2L+1).
$$
Indeed we may include the center of each interval, giving ordinary geometric sums. Clear all four denominators, even if repeated. The result vanishes also at 1, so the exponents counted modulo $v$ occur with even multiplicity.

Use an independent formal basis vector over the rationals for each of the eight arguments, even if some evaluate to the same value. Pair the terms of the cleared expression by equal evaluated exponent. Each difference of paired formal exponents is an integral row of length at most 4. Quotient by the rational span of these rows. Every integral vector killed in the quotient evaluates to zero modulo $v$. Indeed by Hadamard's inequality every nonzero pivot minor has magnitude at most $4^8=65536$, hence remains nonzero modulo $v$. Express the vector using independent rows by Cramer's rule and reduce.

The image of the integral lattice is free abelian and evaluation factors through it. The prescribed cancellations now hold in its Laurent ring over the algebraic closure of the binary field, and the fractions sum to zero in the fraction field. All distinctions from §1 persist. Apply the [pole and least exponent argument](return-turn.md#3-separating-all-steps). For completeness we recall it here.

Group denominators by their rational lines. Using a primitive generator of a line as one basis coordinate $z$, each denominator there is $z^b+z^{-b}$ with $b>0$. Denominators on other lines have no factor $z-\xi$. Thus each line sum is Laurent polynomial. On this line take the largest length $b$ with a nonpolynomial fraction. At a primitive root of order the odd part of $b$, its pole has order at least $2^{\nu_2(b)}$. The denominator has twice this order of vanishing. An off-line numerator cannot vanish identically there, and an on-line numerator cancelling more than half the order makes the quotient polynomial by divisibility of its exponent by $b$. The only shorter length that could supply the necessary pole is $b/2$, excluded in §1. Thus every fraction is Laurent polynomial.

Each nonconstant polynomial fraction is a geometric sum with least positive exponent $b$ or $2b$ on its line. The smallest of those on a line cannot cancel by §1. Consequently every fraction is constant. Evaluating at the original nonidentity roots and inverting the additive Fourier transform shows that $F$ is constant off zero. Indeed a polynomial constant at all these roots has constant coefficients off zero after reduction modulo $X^v-1$.

## 3. A symmetry of order three

Suppose $s=3$ and $[r]\ne[1]$. Take $w$ of order three in the full unit group representing a generator. Repeat §2 over $\mathbb Q(\omega)$ with $\omega$ a primitive cube root, using four formal basis vectors for $1,r,U,V$ and multiplication by $\omega$ to represent multiplication by $w$. Evaluate Eisenstein integers by $\omega\mapsto w$.

A cleared exponent has squared length at most 8, since it comprises four unit summands, at most two per coordinate. Thus each difference row has squared length at most 32. Nonzero minors of size at most three have norm at most $32^3$. For size four observe that on each difference row the entries at $1,U$ agree modulo 2, as do those at $r,V$. In each pair their sum in either cleared exponent is $1+\omega$ modulo 2. Subtracting columns gives a factor of four in the determinant. After division its norm is at most $32^4/16=65536$. Thus every nonzero pivot minor survives reduction, since two is invertible. The lattice argument applies unchanged.

The denominator lines for $1,w$ are distinct since a nonzero vector and its multiple by $\omega$ are rationally independent. The same holds for $r,wr$. Each rational line contains at most two denominators.

First assume all denominator steps are distinct up to sign. Each line sum is Laurent and supported on that line. To see the support assertion, consider a nonzero coset modulo the primitive generator of the line. An off-line numerator contributes at most one monomial to that coset. The largest contributing denominator there has a pole of strictly higher order than any smaller length at a primitive root of order its odd part, since a monomial never vanishes. Hence there is no contribution. The line sums therefore are constant since the lines meet only at zero.

If the denominators $1,r$ are on the same line this suffices by Fourier inversion. Otherwise a line containing $1,wr$ forces $r,w$ each to be alone, by multiplying this dependence by $\omega$ and using $\omega^2\notin\mathbb Q$. Likewise with the two pairs interchanged. A singleton denominator gives a constant fraction and so does its rotation. This finishes the distinct case.

If cross steps coincide, we may take $r=w$ by choosing the generator and sign. This time lift with three vectors $1,U,V$, representing $r$ by $\omega$. Each exponent uses one numerator and three denominator summands. Its squared length is at most $1+9=10$, so the pivot norms are at most $40^3< v$. There are three distinct rational lines with steps $1,\omega,\omega^2$. The two outer fractions, on singleton lines, must be Laurent polynomials supported on their own lines by the preceding pole argument. Their rotations give the same conclusion for the two middle fractions, now supported on the middle line. The outer fractions must then be constant, as desired.

## 4. Small boundary

For even $s$ with $[r]\ne[1]$ and $r^2\ne-1$, [§§2–4 of the quarter-turn argument](quarter-turn.md) already apply. Those sections use the involution for the symmetry and only the constant middle-third sum to exclude the two exceptional points. The remaining cases are $[r]=[1]$ and the doubled steps $[2],[1/2]$ for odd $s\ge5$.

Extend each interval by including zero. For equal steps the extended $F$ changes value at most $A=4$ times along the cyclic order of residues. For doubled steps rescale the argument so one interval is read at speed one and the other at speed two, giving $A=6$. By invariance the same bound holds along every direction in $H$.

Some $[w]\in H$ has no nonzero relation $a+bw=0\bmod v$ with $|a|,|b|\le6$. Otherwise every class has a rational representative of height at most six (maximum of absolute numerator and denominator in lowest terms). Squaring it gives height at most 36, and its value agrees up to sign over the rationals with the small representative of the square, since cross products differ by at most $432<v$. Iteration is impossible starting from any nonidentity class, whose height is at least two.


Color the unit cells of the square grid by $F(x+wy)$ at integer coordinates $(x,y)$ and take the quotient by the lattice $x+wy=0\bmod v$. On this torus the edges separating colors have even degree at each vertex and number at most $A$ in each direction. Decompose them into edge-disjoint closed walks. Each lifts to a closed walk in the plane by the no-relation property. A walk with $i$ horizontal and $j$ vertical edges bounds modulo two at most $ij/4$ cells, since its bounding box has sides at most $i/2,j/2$ (split at repeated vertices and take the symmetric difference of interiors). Project these fillings and add modulo two. Their combined size is at most $A^2/4$. They have the same boundary as the original coloring, so by connectedness they give one of its two colors.

A nonempty color on the nonzero residues occupies at least $2s$ cells, exceeding this bound except for equal steps and $s=2$. In that case only one orbit of four residues can occur on the small side. On $G$ this would make $F$ a constant plus two point masses interchanged by a square root $i$ of $-1$. The constant-sum hypothesis says $B(x)+B(ix)$ is constant. It cannot be one since $B$ occupies less than half of $G$. It cannot be zero since the sum of squares of the complementary pairs is
$$
       \sum_{j=1}^{\lfloor v/3\rfloor} j^2 \not\equiv 0\bmod v
$$
by the usual cubic formula, yet invariance under $i$ would negate it. This proves the claim.

Prepared with extensive assistance from Astra 6.3. The argument and the earlier arithmetic reductions are drafts, without an end-to-end Lean proof.


## 5. Removing the test at small primes for every direction

When projecting at the **smaller** prime $v=p$ with no odd old valuation, $r=q\bmod p$ may represent any opposite pair. The [previous finite calculation](sparse-steps.md#3-testing-nine-disjoint-sets-of-rows) tested smaller odd primes as steps at the larger prime. This distinction matters. The new [all-directions check](audit_all_slopes.py) establishes the following statement under the translated sine equations.

* For $5\le v\le104976$ prime, $F=0$, with the single possible exception $v=29$, $r=\pm12$, $D=L=4$.

Here the sine equations mean orthogonality of $F$ itself to all translated signatures. For $251<v\le104976$, use the earlier count of **twenty** primes requiring the row argument. The script verifies membership for twenty distinct primes and tests every step $1\le r\le h$ at each. The same two differences work even if the steps coincide. The nine disjoint spanning sets exist for all 40,920 choices, using rows through at most 153. For smaller primes, if the polynomial gcd is nontrivial, the script matches the two interval lengths by their inner products with every translate of the primitive-root signature. It also tests the surviving nonzero word against **all** translated sine signatures. The illustration gives its eight positions. This exception is real for the sign equations alone. It says nothing about failure of a Lucas sequence.


In particular no signature computation is needed for the [explicit two-prime range](two-prime-map.md#the-explicit-bound) with $p\le104976$. At $p=29$ that range already has $q<29^2$, where the larger-prime check applies. For example the script checks primality by trial division for
$$
 p=104971,\qquad q=7702218677849,\qquad \lfloor q/p^2\rfloor=698,\qquad q\equiv-10\bmod p.
$$
Thus $150(698+1)<p$. The exponents are arbitrary.

Run both Python scripts with Python 3.10 or later and SymPy, assertions enabled. The first script is the earlier calculation used for the count of twenty. [BoundaryArea.lean](BoundaryArea.lean) checks the small cross-product estimate and the area sum in §4, assuming the per-walk bounds. It leaves the geometric and Fourier arguments on paper.

~~~sh
python3 -B audit_sparse_steps.py
python3 -B audit_all_slopes.py
cd ../../lean
lake build FirstPrimes.QuarterObstruction
lake env lean ../lucas-frontier/sieve/BoundaryArea.lean
~~~
