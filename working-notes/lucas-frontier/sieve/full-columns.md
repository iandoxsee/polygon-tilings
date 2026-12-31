# Removing every lower level for nonreal roots

**Proof draft for review.** Retain the field $K_n$, unramified character space $V$, Lucas subspace $W$ and kernels $I_p$ of [the simultaneous comparisons](deep-lucas.md). Fix a nondegenerate coprime sequence with nonreal roots and $Q\not\equiv2\bmod4$. At a sufficiently large failure we claim
$$
 \dim (W+L)/L\ge n^{1/2-o(1)},\qquad L=\sum_{p\mid n}V^{H_p}.                 \tag{1}
$$
Omit $p=2$ if $2\parallel n$. At a repeated prime take $H_p=I_p$. At each odd singleton take **any** nontrivial subgroup of $I_p$ of index $e_p$ subject to
$$
   e_p\le p^{1/4-\epsilon}\quad\text{for }p>\sqrt{\log n},
      \qquad 0<\epsilon<1/4\text{ fixed}.
$$
At smaller singletons any nontrivial subgroup works. There is no prime-count restriction. In particular one may take squares at all singletons $p\ge5$. The rank bound is uniform in the choices, with thresholds depending on the sequence and $\epsilon$.

The new device is to pair **columns by permutations**. The pair must stay in the same local class at two neighboring columns. Random shifts can satisfy this at a substantial cost in density. Permutations preserve the full number of columns and keep the rows short.

![Cycles of local residues preserving both square classes modulo 17.](full-columns.svg)

For example, with step 2 modulo 17, omit 0 and 15 because one of the tested entries would be zero. The diagram gives one possible cycle in each remaining cell. The proof below chooses cycles simultaneously at all relevant primes. The example illustrates the local operation, without imposing a size bound at 17.

## 1. Operators and words

The sign image of $W$ contains the span of translates of $(1+h)F$, $h\in J$, where $F$ is a folded prefix with fixed irrational cutoff $x=\arccos(|P|/(2\sqrt Q))/\pi$, optionally added to one with cutoff $1/3$ or $1/6$, up to a constant. This follows from the [unramified ratios](class-growth.md#1-from-failure-to-unramified-classes). Work on unfolded residues, which duplicates rows without changing ranks. The group $J$ is full or inertia at the largest odd prime $q$, with $n=q^a b$ and $b\le q+1$ in the latter case.

Let $A$ be the product of $1+\tau_p$ where $\tau_p$ generates $H_p$. It kills $L$. If $J$ is full we need only the rank of the translates of $AF$, losing at most one dimension on passing to differences. For inertia at a repeated $q$ one further difference there preserves the rank because $1+\tau_q$ is injective on its own image by odd order. For inertia at a singleton $q$, replace $H_q$ in the column construction by $H_q^2$. This is nontrivial for large $n$ since $q\ge\sqrt n-1$, and its index is at most $2e_q$. The resulting operator contains the extra factor $1+\tau_q$ because $1+\tau_q^2=(1+\tau_q)^2$. Thus the translated span we bound is contained in the sign image of $AW$ in the inertia cases. Call the resulting operator $A'$.

Use local representatives on the unfolded residues. The local groups inject into the folded group except possibly if the complementary conductor divides two. In that case use the full preimage of the chosen subgroup in local units before taking its powers. A generator still maps to a generator, and the same estimates hold.

## 2. Paired columns

Put
$$
 B=\lfloor\sqrt n/(10^6 R)\rfloor,\qquad
 R=\prod_{p\le\sqrt{\log n}}p=n^{o(1)} .
$$
Take unit rows $B<i\le 2B$ of $F(iX)$ and columns $X$ with $X,X+R$ both units. The last condition is local at each prime. At each repeated prime $p^a\parallel n$, partition local columns by their residues modulo $p^{a-1}$. Each such cell has $p$ elements. At each selected singleton $p$, partition local columns by the pair of multiplicative cosets of $X$ and $X+R$ modulo the chosen subgroup in $\mathbb F_p^\times$. A singleton 2 uses no operation.

For small singleton $p\mid R$ each cell has size equal to the subgroup order, at least two. At a large singleton let $e$ be its index including the possible extra factor of two. Every occupied cell has size at least
$$
                          (p-2)/e^2-\sqrt p.
$$
Expand both coset indicators in the characters trivial on the subgroup, extended by zero at zero. The trivial pair contributes $(p-2)/e^2$, and all other sums before division have magnitude at most $\sqrt p$ by the [Jacobi sum calculation](escape-complex.md#5-a-genuine-odd-character-refinement). In particular the size minus one is at least $p^{1/2+\epsilon}$ for all sufficiently large $n$.

In each cell choose a uniform random cyclic permutation of its elements. For each $p$ use this permutation at that coordinate only. The permutations commute. For $D$ a subset of selected primes write $X_D$ for the column with exactly those permutations applied. Replace each column by
$$
        \sum_D\left[F(iX_D)+F(i(X_D+R))\right].                        \tag{2}
$$
For both bases, every change in a prime coordinate has multiplicative ratio in the corresponding subgroup. Each column as a function of $i$ therefore belongs to the translated span of $A'F$ by the geometric sum identity. We need no commutation between multiplication and permutation. For each row, each map $X\mapsto X_D$ is injective, so its contribution is supported on $O(RB)$ columns by crossing at most four jumps. Thus the total row weight is at most $n^{1/2+o(1)}$.

## 3. Why the base crossing survives

Choose $Y=iX$ with $Y/n$ in the interval $(x-3Ri/(4n),x-Ri/(4n))$, requiring $Y,Y+Ri$ units. The base pair crosses just the irrational jump. For a specified nonempty $D$, write $r=\prod_{p\in D}p$. The offset $i(X_D-X)/n$ modulo one has exact denominator $r$. Each numerator has probability at most
$$
           n^{o(1)}r^{-1/2-\epsilon}.
$$
Indeed the selected coordinate at each prime is uniform on every other element of its cell, independently across primes. The small primes cost at most $R$, since they are used at most once. At large repeated primes use $1/(p-1)$. To cross any jump an offset must lie within $O(n^{-1/2})$ of a difference from the base jump. These differences are zero and a fixed finite list of irrational numbers of the form $-2x$ or $\pm y-x$ with $y=1/3,1/6$. For some $c>0$ there can be no such offset of denominator $r\le n^c$, since a nonzero offset misses zero by $1/r$ and the others are excluded by the [fixed Lucas angle bound](reflected-grids.md#5-returning-to-a-fixed-lucas-sequence) $\|6t x\|\gg t^{-C}$. Apply this also with $t=2r$ as needed.

For $r>n^c$ there are $O(1+r/\sqrt n)$ possible numerators. Summing over $n^{o(1)}$ divisors gives probability
$$
   \le n^{o(1)}\big(n^{-c(1/2+\epsilon)}+n^{-\epsilon}\big)=o(1).
$$
There are $n^{1/2-o(1)}$ eligible rows and as many eligible base positions per row by inclusion-exclusion. At two the step is even, and elsewhere at most two residues are forbidden. Averaging gives a common choice of permutations retaining $n^{1-o(1)}$ hits. The [composite column count](projected-rank.md#5-counting-columns-at-a-composite-modulus) with box size $4RB$ applies since $8(4RB)^2<n$. Columns of multiplicity above $T$ contribute $O((RB)^2/T)$ hits. Taking $T=n^\eta$ for arbitrarily small fixed $\eta>0$ leaves at least $n^{1-\eta-o(1)}$ occupied columns. A row basis covers these columns, proving (1).

## 4. Moving single prefixes at odd levels

The same proof applies to an arbitrary nonconstant **single** prefix at odd conductor $n$, or twice odd conductor, with identical subgroup choices. This does not assume a uniform irrationality measure. In particular it applies at a sampled level with $4\mid Q'$ and nonconstant word. For twice odd conductor one may either work as above or pass to the odd conductor with the complementary cutoff.

If $n\min(x,1/2-x)>\sqrt n/1000$, use §3 but take $c=1/10$. No nonzero small offset can approach zero and at most one reduced fraction of denominator at most $n^{1/10}$ can approach $-2x$, by rational spacing. If its denominator contains a singleton $p\le\sqrt{\log n}$, prescribe the unique residue of $Y$ modulo $p$ that makes the shifted corner zero there. This is a unit and compatible with $p\mid R$. It costs at most $n^{o(1)}$ in the incidence count. Otherwise the chance of that one fraction is at most $1/2$, since repeated primes are odd and large singleton cells have at least three elements. All larger denominators cost $o(1)$ as above.

In the complementary case the support after complementing if needed has size $O(\sqrt n)$. Take one unit $Y$ in that support and make the single-base construction (omit $X+R$ and its coset). No other corner can return to the arc for small denominators by separation from zero. The same large-denominator calculation gives a nonzero column and hence $A'F\ne0$. Its support is at most $2^{\omega(n)}O(\sqrt n)$, so the translates have rank $n^{1/2-o(1)}$ by covering the entire group.

For $Q\equiv2\bmod4$ and $p^2\mid n$ sampling at $p$ gives $Q'=Q^p$ divisible by four. At a fixed stride the angle is again fixed irrational and §§1–3 apply at $n/p$. At a moving stride with $4\nmid n$ the single-prefix argument applies whenever the sampled word is nonconstant. Under the separate [nonconstancy inputs](stride-window.md#3-what-this-says-for-one-sequence) for the least repeated prime, this gives a bound at that sampled conductor. It makes no claim of full-conductor classes at the original index in this coefficient family.

## 5. A sharp barrier for methods using only short operators

For real roots the sign proof is unavailable. Here is an obstruction to deducing the full-conductor statement from rank lower bounds for short sums alone. This is a binary module example, not a claim about an actual class group or a Lucas failure.

Let $X$ grow, $k=\lfloor\log X\rfloor$, $n$ a product of $k$ primes between $X$ and $2X$, and $G=G_n$. On $\mathbb F_2[G]$ put $S_p=\sum_{g\in I_p}g$, $C=\sum_{p\mid n} S_p$, $W_0=\langle gC+C:g\in G\rangle$. It is entirely a sum of patterns from proper divisors. It is also self-orthogonal for the usual dot product, since inversion fixes $C$ and $C^2=0$ by the even sizes of $I_p$. Its generators obey $w_{gh}=w_g+g w_h$.

For **every** nonzero operator $D$ of weight $r<2^{k-1}$,
$$
                       \dim DW_0\ge |G|/(2kXr)-1=n^{1-o(1)}.
$$
Lift its support to unfolded coordinate tuples including both signs. If $DS_p=0$ for every $p$, the lifted support has even size on every coordinate line. Consequently its size is at least $2^k$. Indeed start at one tuple and successively duplicate each retained tuple at a different point on its next coordinate line. At each step the tuples are still distinct on the coordinates processed so far, so the lines are disjoint. This contradicts the lifted size $2r<2^k$.

In the range $r<2^{k-1}$, some $DS_p\ne0$. One occupied $p$-line of $DS_p$ has every possible local $p$-coordinate. All terms in $DS_{p'}$ for $p'\ne p$ have at most $2r$ possible $p$-coordinates, up to the choice of lifts in the unfolded group. Since $2r<X-1$ for large $X$, $DC$ is nonzero. It has at most $2kXr$ terms. Its translates cover $G$, giving the displayed rank after losing at most one dimension from taking differences. The product of local sign-flip differences at $k-1$ coordinates has $2^{k-1}$ terms and kills every $S_p$, showing the threshold is sharp.

## 6. An upper-bound target involving only primitive characters

Here is a way to test the size requirement in (1) using explicit algebraic numbers. Keep the fixed nonreal setting of §§1–3 and take $N=n$ except that for $n=2N$ with $N$ odd we use the odd conductor. When passing to the odd conductor, relabel the unit coordinate by division by two. The sign word then uses the complementary angle up to a constant. Take the actual unfolded local generators $\tau_p$ of §1 for the original operator $A$ at $N$, before the possible extra difference at $q$. Suppose at least one generator has odd order greater than one, for instance at a repeated odd prime.

Let $\Gamma=(\mathbb Z/N)^\times$. Consider all primitive odd Dirichlet characters $\psi$ of conductor $N$ with $\psi(\tau_p)\ne1$ at every $p\mid N$. Here odd means $\psi(-1)=-1$. Then failure requires
$$
          \sum_\psi v_2\left(\frac1{2N}
               \sum_{j\in\Gamma} j\psi(j)\right)\ge N^{1/2-o(1)},        \tag{3}
$$
with positive least residues and $v_2(2)=1$ in an algebraic closure of $\mathbb Q_2$. The expression in parentheses is $B_{1,\psi}/2$. The sum is independent of the chosen embedding because the set is Galois stable. A bound of order $N^{1/2-\delta}$ for even one allowed selection, for fixed $\delta>0$, would exclude sufficiently late failures there. We do not have that bound.

To prove (3), take the integers $\mathcal O$ of the unramified extension of $\mathbb Q_2$ generated by the roots of unity of order the odd part of $|\Gamma|$. The ring $\mathcal R=\mathcal O[\Gamma]/(1+[-1])$ has a basis indexed by the folded residues and reduces to the folded group ring in characteristic two. Lift $A$ by $\prod_p(1-[\tau_p])$. Intersect its characteristic-zero image with $\mathcal R$ to get a saturated lattice $P$. Its reduction injects into the reduced ring and contains the image of the binary operator. The characteristic-zero characters in $P$ are precisely the indicated odd characters. Each is nontrivial on every lowering kernel and hence primitive.

For odd $a>1$ coprime to $N$ form
$$
 R_a=\sum_{1\le j<N/2,\ (j,N)=1}
      \big(\lfloor aj/N\rfloor-(a-1)/2\big)[j].
$$
Complementary residues have opposite coefficients, so summing on the unfolded group then halving gives $\psi(R_a)=(a-\psi(a)^{-1}) B_{1,\psi}/2$, by replacing $aj$ with its positive residue. Modulo two these rows are signatures of the sine units $\zeta_N^{(1-a)/2}(1-\zeta_N^a)/(1-\zeta_N)$ up to a constant. The sign image of $AW$ is orthogonal to every translate of these rows, by Hilbert reciprocity against units and against $-1$. Inverting its words in the group indices therefore gives a space annihilated by every $R_a$. Inversion preserves the image of $A$ since it changes the product by a unit translate.

Decompose $P$ by the integral idempotents of the odd-order part of $\Gamma$. The trivial component is absent by the odd-order hypothesis. On each remaining component choose $a$ with character residue different from one, possible by the Chinese remainder theorem since odd-order roots of unity retain their order. Then $a-\psi(a)^{-1}$ is a dyadic unit for every character there. The determinant valuation on that component is the sum in (3) restricted to it. The dimension of the reduced kernel is at most that valuation by Smith normal form, with infinite valuation allowed for a zero determinant. Summing proves (3) since §§1–3 gave the lower bound already on the sign image of $AW$.

The [Lean projection lemma](LowerLevels.lean) ([output](lower-levels-lean.txt), [rebuild](verify_split.sh)) confirms the abstract passage from operators to a quotient by inherited spaces. The sign argument, number theory and determinant estimate are paper proofs. For context on the character formulas see Washington, *Introduction to Cyclotomic Fields*, Chapter 4. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and verification. No priority claim is made.
