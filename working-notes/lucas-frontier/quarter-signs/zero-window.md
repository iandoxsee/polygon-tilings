# Synchronizing with one real coordinate when the norm operator vanishes

[Earlier torsion audit](quartet-torsion.md) · [Norm operator](many-norm.md) · [Induction](ZeroSign.lean) · [Paired traces](PairedTrace.lean) · [Kernel computations](ZeroWindow.lean)

**Paper proof draft with Lean and Python checks.** At the two zero-operator primes $1601$ and $1889$, six real observations of just the first Kummer coordinate force synchronization through any number of halvings. They work on the same four labels $1,2,4,8$ at all five centers. The proof gives a witness for every admissible Lucas pair at
$$
                         2^a p^b,\quad a\ge0,\quad b\ge1,
                         \qquad p=1601,\ 1889 .
$$
Here a witness is an odd prime away from the discriminant with first occurrence at that index and odd multiplicity. The arithmetic and elliptic curve arguments are on paper. The finite check in Lean recomputes the sign tables and final bits. This does not establish the rule at every index above 30.

There are two general results. Section 2 reduces synchronization to a real sign test for arbitrary numbers of places, including a dual version needing no inverse signature map. Section 3 proves a terminal nonvanishing theorem for **paired** quartets. This reduces the candidates to a list linear in the degree. For $f\ge9$ that list carries at least $r-1$ independent first terminal vectors at every center. The missing general implication is that the sign test and the terminal obstruction succeed together. The [earlier work](quartet-torsion.md) already tested real signs on quartets. Here we restrict to one coordinate, give an explicit arithmetic certificate via one cyclic unit, and prove a structural guarantee for the restricted family of terminal tests.

## 1. Setup

Take $p>30$ prime, $p\equiv2\bmod3$, $p\equiv1\bmod4$, $K=\mathbb Q(\zeta_p)^+$, $d=(p-1)/2$, $G=\mathbb F_p^\times/\{\pm1\}$, $D=\langle 2\rangle\subset G$, $f=|D|$, $r=d/f>1$. Put $B=\mathcal O_K/2$, a product of $r$ fields of degree $f$. Let $\sigma$ be doubling and $A=B^\sigma$, the binary space of masks. As in [the recursive proof](recursive-norm.md#2-from-a-failure-to-a-single-aligned-orbit), assume full circular digit rank in $K$. Use
$$
     L(u)=(\sigma u-u^2)/(2u^2)\bmod2,\qquad
     \eta_i=\zeta_p^i+\zeta_p^{-i}.
$$
We remove even dyadic valuations by powers of two. The digit identifies global square classes of even finite valuations with $B$ by the circular unit index formula and Dirichlet. Their real negative-sign vectors are a linear function $\mathcal S$ of the digit. The [reciprocity formula](orbit-ambiguity.md#2-reciprocity-with-extra-variables) identifies their signature dot products with residue trace pairings.

We use the following earlier paper inputs explicitly. As usual $P,Q$ are coprime nonzero integers with nonzero discriminant and nontorsion characteristic root ratio. For $p,2p$ the $Q\equiv2\bmod4$ row uses the earlier [positive](trace-screen.md#a-uniform-check-in-the-real-root-case) and [negative](../sieve/squarefree-complete.md) discriminant arguments. A failure in any other row gives the five centers and the square ratios of [the recursive proof](recursive-norm.md). At infinity $a_i=\eta_i$, at the other centers $a_i=1/(\eta_i-c)$, $c=\pm1,\pm2$. Depth two is excluded by the unequal component traces at infinity and the odd centers. Indeed the rational trace is odd there by the trace of $\eta_1$ and by $(3/p)=-1$ respectively, and the cited two-place argument needs $r$ even for this shortcut. **For the general criterion impose $r$ even** or supply this shallow exclusion separately. At the even centers the depth is at least three from the start.

At depth $m\ge3$ the cyclic argument aligns square roots of ratios within every doubling orbit. In particular for any quartet
$$
                         (a,b,c,e)=(a_1,a_2,a_j,a_{2j})              \tag{1}
$$
of distinct roots, the ordinate can be chosen on the positive analytic branch at every dyadic place. Indeed for $F_i=1-ta_i$ the product of the two aligned roots of $F_2/F_1,F_{2j}/F_j$ times $F_1 F_j$ has precisely that property. This works across two different doubling orbits without requiring alignment between them. The letter $c$ inside the quartet denotes its third root.

Use $R=(a-c)(b-e)$, $T=(a-e)(b-c)$, $S=R-T=(a-b)(c-e)$ and the cubic $Y^2=X(X-R)(X-T)$. Use the difference from the positive center. Its formal depth is $m-1$ and residue 1. The [local computation](terminal-trace.md#5-what-remains-at-arbitrary-depth) and [split cubic argument](two-place-norm.md#2-the-iteration-with-an-arbitrary-torsion-discrepancy) give the following facts.

* Every global point in the first formal neighbourhoods has a global half. Indeed both Kummer coordinates have even valuations and zero digit.
* The formal branch can be divided uniquely between successive positive depths. At depth one its two remaining Kummer bits are the component traces of $(a+b)(c+e)$ and $(c+b)(a+e)$ modulo two. A nonzero bit rules out a local double.
* Local halves can differ by arbitrary local 2-torsion. The basis $(0,0),(R,0)$ has first Kummer coordinates $RT,R$ and second coordinates $-R,RS$. Global torsion is the diagonal in this product.

The earlier operator $H$ relates two norm bits of a global class. At $H=0$ every column of its discrepancy matrix is zero. The corresponding inhomogeneous equation still sees the last obstruction, but the homogeneous equation has lost all ability to distinguish corrections. We dispense with both equations here.

## 2. A real test independent of H

Let $J$ be any collection of real embeddings where $R,T$ are both positive. The first coordinate $X$ of every real point is positive modulo squares there, since 0 is the least root. At the root 0 the replacement is $RT$, and at infinity it is 1. Write $U=L(RT)$ and $V=L(R)$. Consider the map
$$
           (x,y)\longmapsto \mathcal S(xU+yV)|_J,
                   \qquad x,y\in A .                               \tag{2}
$$
It kills the two constant masks. **If it has rank $2r-2$, every global half of a formal point that admits a prescribed formal half agrees with that half up to one global torsion point.** Indeed the prescribed formal half has zero digit, so the first coordinate of the global half has digit $xU+yV$ for its local torsion difference. The real observation must vanish. Thus $x,y$ are constants. Subtract the common torsion point and repeat. This works even at the division producing depth one because (2) uses only the digit.

When one terminal bit is nonzero this gives the contradiction at arbitrary starting depth. Formally the observation in [noLift](ZeroSign.lean) is the first-coordinate digit followed by (2)'s sign readout. The terminal detector is the first or second local Kummer class, in a group killed by two. The proof reconstructs the designated depth-one point globally, then applies divisibility once more. It does not assume that point is globally divisible before proving it global.

**Dual form.** Any unit negative only at a subset of $J$ pairs trivially with the first coordinate of a global point. Reciprocity gives a row
$$
            (x,y)\longmapsto
               \operatorname{Tr}_{B/\mathbb F_2}((xU+yV)L(u)).
$$
Consequently any collection of such units giving rank $2r-2$ suffices for synchronization. This part requires neither full signature rank nor the full digit inverse. Existence of the initial aligned product and global division of formal points remain separate requirements. Under full rank one can take units negative at just one embedding.

## 3. A linear list always contains a terminal obstruction

**Paired trace theorem.** Suppose $r>1$, $f\ge7$ and the binary span of the reduced roots in $B$ has dimension $w>d/2+r$. Then some valid quartet (1) has nonzero **first** terminal vector. It is enough that the rank in (2) succeed for all those $j$ with nonzero first vector, and in fact a single success among them suffices. The trace claim holds independently of the norm and real tests.

The dimension inequality holds at all five centers under full circular digit rank in this range. The trace basis gives $w=d$ at infinity. At finite centers the [difference-span argument](terminal-trace.md#the-span-bound) gives at least $d-r$ at even centers and $d-d/\operatorname{ord}_{\pm p}(3)$ at odd centers. The latter order is at least three, and $2d/3>d/2+r$ for $f>6$.

**Proof.** At a fixed place abbreviate the residue roots by $x_i$, so $x_{2i}=x_i^2$. Define
$$
  C(x,y)=\operatorname{Tr}((x+x^2)(y+y^2))
         =\operatorname{Tr}(x y^2+x^2 y).
$$
Suppose every valid first vector vanishes. By Galois translation the pairing of any two roots at this place is zero except possibly between neighbours on the same doubling cycle. Indeed simultaneous multiplication of all labels by an element of $G$ only permutes the places. Self-pairings are zero by alternation.

On a cycle of length $f$ the adjacent values are a single bit by Frobenius. If one, order that cycle as $u_0,\ldots,u_{f-1}$. Consider the $f-2$ linear forms $C(u_i,-)$, $0\le i\le f-3$. Evaluating on $u_{j+1}$, $0\le j\le f-3$, gives a triangular matrix with ones on the diagonal. Indeed the only other possible nonzero entry has $j=i-2$. The common kernel has size four. Every root on a different cycle lies in it, yet there are at least $f$ distinct such residues. Distinctness follows from preservation of the order of $\zeta_p$ and the invertible fractional transformation. This is impossible.

All pairings are therefore zero. The radical of $C$ has at most four elements since its elements solve $x^2+x^{2^{f-1}}=0$ by perfectness of the trace, so $x^4=x$. A totally isotropic subspace $W$ satisfies $2\dim W\le f+2$ by passing to the quotient by the radical. Apply this at every place to the projected root span. Their dimensions sum to at least $w$, a contradiction. The counting bounds used after dualizing the triangular matrix and bounding the radical are checked in [PairedTrace.lean](PairedTrace.lean).

### How many independent terminal vectors survive?

**Quantitative theorem.** Under full circular digit rank, if $f\ge9$, the first terminal vectors of valid paired quartets span a space of dimension at least $r-1$ at each center. At infinity the dimension is exactly $r-1$. Thus if synchronization fails to give a contradiction, the labels failing the sign test must themselves carry the entire terminal span. In particular at least $r-1$ valid labels must fail. This counts labels with the first pair fixed, without dividing by Galois symmetry.

**Proof.** Initially allow all $j$, including repeated roots. With $x=\bar a_1$ put $h=x^2+\sqrt{x}$ in $B$. The first vector is the component trace of $h\bar a_j$ by trace invariance. A binary linear functional on these vectors is specified by a mask $z\in A$. If it kills every vector, $zh$ is orthogonal to all roots under the total trace pairing.

At each place $x$ has degree $f$ because $\bar\eta_1$ does and the change of variable is invertible. In particular $h^2=x^4+x$ is nonzero. At infinity the roots are a basis and $zh=0$ forces $z=0$. At a finite center the differences span $(1+\sigma_b)B$, $b=2$ or $3$ according as the center is even or odd, by the [span calculation](terminal-trace.md#the-span-bound). Thus $zh$ is fixed by $\sigma_b$, since the adjoint of $\sigma_b$ is its inverse.

If $z$ is one at some place, fixedness there implies that $\sigma_b z$ is also one there and $h=\sigma_b h$ there. Squaring gives $\delta^4=\delta$ for $\delta=x+\sigma_b x$ in this residue field. At an even center $\delta=x+x^2$, forcing $x^{16}=x$, impossible. At an odd center write $t=\bar\eta_1$ at this place. Then
$$
      \delta=\frac1{1+t}+\frac1{1+t^3+t}
             =\frac{t^3}{(1+t)(1+t^3+t)}.
$$
This gives a nontrivial polynomial for $t$ of degree at most four over a field of degree at most two over $\mathbb F_2$. Indeed $\delta\ne0$ and the leading coefficient after clearing denominators is $\delta$. This contradicts $f\ge9$.

So all labels together have rank $r$. The only invalid labels are $1,2,2^{-1}$. The first gives zero by alternation, and the latter two give the same vector by symmetry and Frobenius invariance. Removing them costs at most one dimension. At infinity the total trace is zero on every valid label by self-duality of the trace basis, proving equality.

The counting corollary also follows by encoding each of the $2^r$ linear functionals by its value on the adjacent vector and on each failed label. If all passing labels have zero first vector, this encoding is injective. The lemmas `failures`, `noFixed` and `oddDifference` in [PairedTrace.lean](PairedTrace.lean) check this counting step and local identities. The field and span arguments are on paper. The [direct computation](audit-zero-signs.txt) checks both ranks separately at the four example primes. At 1601 and 1889 the valid ranks are three at infinity and four at all finite centers.

**At infinity two choices suffice.** Write $t_i$ for the component trace vector of $\eta_i$. It is the doubling-orbit sum in the normal basis, hence $t_1\ne t_3$ whenever $3\notin D$. The first vector at $j=4$ is $t_1+t_3+t_7+t_9$ by the trace product identity. At $j=3$ the first and second vectors are $t_1+t_7$ and $t_1+t_9$. All three cannot vanish. Under the congruences above 3 is a nonsquare and $D$ lies in the square subgroup when $r$ is even. This explains the role of mixed orbits. At $p=521$ the $j=4$ vector is zero but $j=3$ works. Conversely at 137 the chosen sign interval for $j=3$ has deficient rank while $j=4$ works.

**A consequence specific to zero norm operator.** Under the arithmetic assumptions of §1 with even $f$ and $H=0$, depth three is impossible at every center satisfying the dimension bound, without any sign rank test. Choose a paired quartet with nonzero terminal vector. Its initial global point has formal depth two, so has a global half. Its designated depth-one half differs from that global half by a torsion tuple. The latter has zero norm discrepancy, yet the designated half has nonzero discrepancy. Equivalently (1) of [the operator proof](many-norm.md#1-the-operator-for-the-corrections) is the zero map. No iteration through an intermediate depth is being assumed here.

## 4. An explicit one-unit computation

Use $j=4$. For any embedding $i$ with $48i<p$, the four original real traces are decreasing and exceed 1. At every finite center the reciprocals are monotone on this interval since there is no pole between the four values. In all cases $R,T>0$.

Use $s_k=1/(1+\zeta_p^k)$ modulo two in the full cyclotomic algebra. Thus $s_k$ is the sum of $\zeta_p^{kj}$ for odd $1\le j<p$ and $s_{-k}=1+s_k$. At infinity write
$$
 r_0=s_3+s_5+s_6+s_{10},\qquad
 t_0=s_7+s_9+s_2+s_6.
$$
These are $L(R)$ and $L(T)$ by factoring the two differences in each matching into sine units. Equivalently each difference has digit $\eta_j/(\eta_i+\eta_j)$ for the ordered edge $i,j$. At finite centers the common change to both digits is the sum of the four denominator digits. With $b_k=s_k+s_{3k}$ it is
$$
 z=0\quad(c=\pm2),\qquad
 z=b_1+b_2+b_4+b_8\quad(c=-1),\qquad
 z=b_1+b_{16}\quad(c=1).
$$
Indeed $L(\eta_i+1)=b_i$, $L(\eta_i-1)=b_i+b_{2i}$, and the even denominator digits are constant across labels. Hence (2) uses $U=r_0+t_0$, $V=r_0+z$. The first terminal vector is the component trace of $x(x^2+x^8)$ for $x=a_1\bmod 2$, by [lag](ZeroSign.lean).

At both primes 3 generates $G$. Form vectors in the cyclic order $i_k=|3^k|_p$ of least absolute magnitudes, starting at $k=0$. The sign vector of the circular unit $E_3=1+\eta_1$ has bits $s[k]=[3i_k>p]$. Its digit has coefficients $b[k]=[i_k\equiv1\bmod3]$ in the self-dual trace basis, by the [three-term recurrence](trace-screen.md#the-trace-identity). The signature of $\sigma_{3^j}E_3$ has coefficients $s[k+j]$ whereas its digit has coefficients $b[k-j]$. The directions are opposite.

In $\mathbb F_2[X]/(X^d-1)$ take the inverse $u$ of $s$. This simultaneously verifies the full orbit length (a shorter period would prevent invertibility) and that the signatures span. By reciprocity, their digits span as well, since the Gram matrix of the signatures is invertible. The product of the conjugates $\sigma_{3^{-j}} E_3$ with $u[j]=1$ is negative only at the identity embedding. Its digit is
$$
                         \beta=u(X^{-1})b(X).
$$
Thus the sign at embedding $3^i$ of an even-valuation class of digit $z$ is the binary dot product of $\beta$ with the cyclic right translate of the coefficient vector of $z$ by $i$ positions, meaning coefficient $k$ receives old coefficient $k-i$.

A mask basis is given by the sums of the trace basis elements on the four doubling orbits starting at $1,3,9,27$. Indeed Frobenius fixes each sum, and they are independent by the trace basis. They need not be individual place projectors. Their sum is 1, so taking the first three for each of $x,y$ selects representatives modulo constants. Multiply the masks by $U,V$ in the binary cyclotomic algebra, then apply the preceding dot products. Encode each row with the first three mask bits in the low positions.

| $p$ | Center | Embeddings | Six packed rows | First terminal vector |
|---:|---|---|---|---:|
|1601|$\infty,2,-2$|1,2,3,5,6,9|54,55,37,47,40,32|15 at infinity, 5 at even centers|
|1601|$-1$|1,2,3,4,5,6|6,31,5,52,15,24|15|
|1601|$1$|1,2,3,4,5,6|46,15,53,60,55,32|15|
|1889|$\infty,2,-2$|1,2,3,4,5,6|21,16,39,59,15,1|5|
|1889|$-1$|1,2,3,4,5,6|21,48,31,3,63,33|3|
|1889|$1$|1,2,3,4,5,6|53,8,63,59,47,9|3|

The last column uses the same four orbit sums as basis. Absolute component trace of a residue is the Frobenius sum, so its coefficients are the parities on the orbits. All six tables have rank six and every terminal vector is nonzero. This proves the stated implication by §2. Transfer to all exponents uses [powerOdd](PowerDescent.lean).

## 5. Verification, limits and the eventual theorem

* [Direct audit](audit-zero-signs.py) and [output](audit-zero-signs.txt) use elimination on all odd sine quotients, direct edge digits, ordered real signs and all three terminal matchings. The extra primes 137 and 521 illustrate the two different ways fixed choices can fail.
* [Dual audit](audit-window-dual.py) and [output](audit-window-dual.txt) use polynomial inversion, one circular unit, the lag formula and the short digit expressions. The two programs agree row by row after ordering their mask bases alike. An initial version of the dual calculation shifted sign and digit vectors the same way and failed the rank cross-check. The opposite directions above are essential.
* The dual audit independently verifies the zero operator. Multiply the $f$ conjugates of $1+\eta_1$ modulo eight and write the result as $1+2a$. The test $a+a^2=0\bmod4$ means its square is 1 modulo sixteen, hence all its second norm bits vanish. Its conjugates span the digit space before trace and therefore the first norm bits after trace. This forces $H=0$ by [the norm construction](relative-norm.md#2-class-and-norm-inputs).
* [ZeroWindow.lean](ZeroWindow.lean) recomputes the size and order checks, the cyclic inverse tests, the six tables and the terminal vectors by kernel reduction. It verifies detection of every nonzero six-bit word. The finite arithmetic uses binary integers with cyclic shifts for polynomials, with zero constant representative modulo $\Phi_p$ in the cyclotomic computations. [ZeroSign.lean](ZeroSign.lean) proves the abstract arbitrary-depth obstruction and [PairedTrace.lean](PairedTrace.lean) checks parts of the paired argument. The correspondence of the encoding to the number field, global Kummer and class group arguments, geometric input, and assembly of the Lucas result are paper proofs. Run [check-zero.sh](check-zero.sh) with the same arguments as [check-recursive.sh](check-recursive.sh) and its output directory as the final argument, i.e. the 15 arguments used by [check-many.sh](check-many.sh). See the [check log](zero-checks.txt) and [kernel replay](zero-kernel.txt).

The universal synchronization problem remains open. The narrow interval at $j=4$ alone cannot always work, since it has at most $\lfloor p/48\rfloor$ rows and needs $2r-2$ independent rows. The next target is to control the set of failed sign tests as $j$ varies, allowing all real embeddings with positive $R,T$ and, where necessary, the other Kummer coordinates. Proving terminal nonvanishing separately from rank is insufficient.

The [existing uniform eventual theorem](effective-granville.md) is logically separate. The Lean check here also imports and prints the type and axioms of [sharpTail](ExceptionWindow.lean). It gives an odd primitive prime of multiplicity **one** for every admissible pair simultaneously for every $n\ge2^{1443 b^{10000}}$, $b=2^{2(2^{5800})^{300}}$. No search up to this bound is proposed.
