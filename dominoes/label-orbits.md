# Irreducibility by square relations at a single width

**Research draft for independent review.** We propose an exact finite test for Stanley's original polynomial at any width. It uses the real cyclotomic field and its subfields, with no assumption on Sylvester–Pell squares or the all-width recurrence proof. The test can still be expensive. It leaves open a simple divisibility classification and the exact density. Ian Doxsee used Astra extensively for mathematics, code and exposition.

A recurrence has many exponential terms. Asking whether two terms coincide measures its length. Asking whether all terms are algebraic conjugates measures whether the original polynomial can split over the rationals. Here is what happens for three small boards.

~~~text
Width        Choices        Degrees of rational factors
  6              8          1 + 1 + 3 + 3          all roots distinct
  7             16          8 + 8                  all roots distinct
  9             32          32                     one factor
~~~

The method first compresses the sign choices to the bits on which algebraic dependencies put constraints. Then it tests whether the remaining symmetries can move between every choice of those bits.

## 1. Work over a smaller field

Put $n=k+1$, $h=\lfloor (n-1)/2\rfloor$, $F=\mathbb Q(\zeta_n+\zeta_n^{-1})$, and $G=\mathrm{Gal}(F/\mathbb Q)$. The group acts on positions $1\le j\le h$ by multiplication by units modulo $n$, identifying opposite residues. Write

$$
b_j=\frac{6+\zeta_n^j+\zeta_n^{-j}}{2+\zeta_n^j+\zeta_n^{-j}}.
$$

If $n$ is even add a fixed position $*$ with $b_*=n/2$. Let $J$ be the resulting list. Stanley's reciprocal roots, with multiplicity, have labels $\epsilon\in\{\pm1\}^J$ and values

$$
2^{-h}\prod_{j=1}^h(1+\epsilon_j\sqrt{b_j})
\quad\text{times }\epsilon_*\sqrt{b_*}\text{ if the extra position is present}.
$$

Indeed factor $A_j/2$ out of both branches in the [rectangle expansion](stanley.md). The product of the positive $A_j=2\cos(\pi j/n)$ is 1 for odd $n$ and $\sqrt{n/2}$ for even $n$, by the [block product](irreducibility.md#the-galois-action-on-branch-choices).

The field $E=F(\sqrt{b_j}:j\in J)$ is Galois over the rationals. Its automorphisms act on labels by signed permutations, using positive square roots as reference. **Irreducibility is equivalent to transitivity on labels.** Each label orbit gives a rational factor. Conversely the all-positive label has a unique value, since every negative branch strictly reduces absolute magnitude and changing only the extra sign negates the value. Transitivity therefore makes all values distinct and conjugate. For $n=2$ this includes the empty product with two overall signs.

## 2. An exact subset test

For $S\subseteq J$ let $b_S=\prod_{j\in S}b_j$ and let $G_S$ be its setwise stabilizer as a subset. Form the binary vector space

$$
V=\{S:b_S\in F^{\times2}\},\qquad d=\dim_{\mathbb F_2} V
$$

with symmetric difference as addition. The following formula counts label orbits exactly.

**Subset criterion.** Count one for each $G$-orbit of subsets $S$ for which $b_S$ is a square in the fixed field $F^{G_S}$. Include the empty set. The answer is the number of label orbits. In particular irreducibility means that only the empty set passes. With distinct roots this is also the number of irreducible factors. With repeated roots use the count only for label orbits.

**Proof.** The space of rational functions on the finite label set has the basis of sign monomials $\prod_{j\in S}\epsilon_j$, by orthogonality on the sign cube. Its invariant subspace has dimension the number of label orbits, by taking indicator functions. The group permutes basis vectors up to sign. Each orbit of basis indices contributes one invariant dimension if its stabilizer never changes the sign, zero otherwise. Indeed the coefficient of one representative determines all the others, consistently exactly in the former case. For a lift of $g\in G_S$, the sign is its action on $\sqrt{b_S}$. To fix this root under every such lift is precisely to belong to $F^{G_S}$, as claimed.

## 3. A criterion using a basis of V

A second version avoids enumerating the subsets in $V$ once a basis is known. All square classes in the first step are over the rationals.

1. Take the products of $b_j$ over each $G$-orbit of positions. These are the [block products](irreducibility.md) $R_m=L_m/\Phi_m(-1)$ for $m\mid n$, $m>2$, together with $n/2$ for even $n$. **Require their independence modulo rational squares.**
2. **Require that the odd-order subgroup of $G$ fixes $V$ pointwise.**
3. Let $H$ consist of the $g\in G$ that fix every basis subset $S$ of $V$ and also fix $\sqrt{b_S}\in F$ for these subsets. **Require $[G:H]=2^d$.**

The three conditions together are necessary and sufficient for irreducibility. When the first two hold the exact label orbit count is $2^d/[G:H]$. In particular $d>v_2(|G|)$ rules out irreducibility. For $d\le2$ the first two conditions suffice.

**Proof.** Over $F$ the available sign flips are exactly $V^\perp$ by multiquadratic theory. One can see this by taking the annihilator of the available flips. A subset annihilates all flips exactly when its root product is fixed over $F$. Quotienting labels by these flips leaves the dual space $V^*$, by recording their sign monomials for a basis. The induced action of $G$ is affine. Its linear part permutes subsets on the dual side. An element acts trivially precisely when it fixes the basis subsets and the corresponding root products. Thus the kernel is $H$.

Step 1 is necessary by the subset criterion on unions of whole blocks. A transitive abelian permutation group acts regularly after division by its kernel, since fixing one point then fixes all points. Hence in the transitive case the image has order $2^d$ and every odd-order element is in the kernel. This proves necessity.

Conversely assume steps 1 and 2. The odd-order elements now act by translations, necessarily trivial by their odd order. Thus the image is a 2-group. For **any** orbit in $V^*$ its affine span is the whole space. Otherwise the annihilator in $V$ of the span of its point differences is nonzero and invariant. A 2-group acting linearly on a nonzero binary space fixes a nonzero vector, by counting nonzero vectors modulo two. Choose such a fixed $S$. Its sign monomial is constant on that orbit and all group elements preserve the subset. Its value there is nonzero, so all elements must preserve its sign. This gives a nonempty union of whole blocks with rational square product, contradicting step 1.

By commutativity a point stabilizer fixes every point in its orbit. An affine map fixing an affinely spanning set is the identity. Thus every orbit has size $[G:H]$, proving the count and sufficiency. For $d=1,2$ the smallest power of two at least $d+1$ is $2^d$, and a spanning orbit has at least $d+1$ points. Dimension zero is immediate.

In particular when $V$ consists of whole blocks only, the induced action is by translations. Step 1 alone then suffices by the same spanning argument. This recovers the operative part of the [norm criterion](irreducibility.md) whenever the valuation descent forces whole blocks.

## 4. Exact checks and limitations

Run from the repository root using Python 3.10 or later and SymPy 1.14, with assertions enabled.

~~~sh
python3 dominoes/label-orbits.py 64 15
~~~

The first limit is $n$ for the two group calculations. The second controls much slower direct rational factorization. [The program](label-orbits.py) first imposes necessary square tests at split primes $\ell\equiv1\bmod n$, skipping zero reductions. A genuine square of a local unit reduces to a square. All survivors are tested by factoring $Y^2-b_S$ over the exact field $F$ and checking the action on any root. The finite prime filter alone never certifies a square. The program uses the full space to cross-check the basis criterion. Discovering a basis efficiently at very large $n$ remains a separate problem.

For a check independent of the square tests, the polynomial on the reciprocal roots can be built entirely over the integers. Write the characteristic polynomial of the path on $n-1$ vertices as $X^{[2\mid n]}W(X^2)$ by its two-term determinant recurrence. Then $W$ has roots $A_j^2$. The power sum of the two branches at $A$ starts at $2,A$ and satisfies $f_{i+2}=A f_{i+1}+f_i$. Write $f_i=A^{i\bmod2}g_i(A^2)$. The product of the $g_i$ values is $\operatorname{Res}(W,g_i)$. For odd $n$ the omitted $A$ factors multiply to one. For even $n$ the overall sign doubles even sums and kills odd sums. Newton identities now give the monic polynomial, which we factor directly. Taking reciprocals preserves degrees and multiplicities.

| $n$ | $d$ | Label orbits | Direct degrees with multiplicity |
|---:|---:|---:|---|
| 7 | 3 | 4 | 1, 1, 3, 3 |
| 8 | 1 | 2 | 8, 8 |
| 10 | 1 | 1 | 32 |
| 12 | 1 | 1 | 64 |
| 14 | 3 | 4 | 16 twice, 48, 48 |
| 15 | 1 | 1 | 128 |

The two criteria agreed for every $2\le n\le64$. Direct factorization agreed on irreducibility at every $2\le n\le15$ and on the orbit count in all the simple-root cases in this range. At $n=14$ the degrees of the distinct factors sum to 112 although the full degree is 128. At $n=8$ and $10$ the same dimension gives different answers. These checks separate the two questions the [recurrence manuscript](manuscript.md) and this note address.
