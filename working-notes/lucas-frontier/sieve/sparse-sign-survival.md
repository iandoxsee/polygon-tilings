# A sine unit with no short constant-sign relation

**Proof draft for review.** Ian Doxsee used Astra 6.3 extensively. This note gives a uniform sign argument and a sufficient criterion for eventual Lucas witnesses. It is written mathematics, with [small checks](check_sign_torus.py) and no end-to-end Lean claim. The basic version chooses the sine unit after bounding the number of factors. The last section explains exactly which extra products appear when this choice is reversed.

**Sharp statement.** Fix an odd prime a and a support bound r. At all sufficiently large n, the only nonempty products of at most r distinct folded labels with constant sign are unions of complete fibers G_n → G_{n/a} when a² divides n. In all other cases each sign has a proportion bounded below in terms of a and r. We first prove a convenient version without exceptions. The final section removes the size restriction on a and gives examples.

![At index 27 a complete fiber gives a constant negative product](sparse-sign-survival.svg)

## A uniform statement independent of the factorization

For every fixed r≥1 and every fixed odd prime a>r+1 define the continuous real trigonometric polynomial

    f_a(t) = E_a(exp(2πit)),     E_a(Z) = Z^{−(a−1)/2}(1−Z^a)/(1−Z).

At integers f_a=a. Away from integers f_a(t)=sin(πat)/sin(πt). Let $G_n=(\mathbb Z/n)^\times/\{\pm1\}$. For all sufficiently large n depending only on r,a, every nonempty set I of at most r distinct labels in G_n has the following property:

    product_{j in I} f_a(j x/n)

assumes both positive and negative values as x runs over units modulo n. In fact both occur with proportion bounded below by c(r,a)>0.

This holds whether or not a divides n. To get actual units E_a(ζ_n), select a from three fixed distinct odd primes >r+1, preferring any absent from n. If absent the ratio of numerator and denominator is a unit by conjugacy. Otherwise n/a has at least two distinct prime factors, so both numerator and denominator are units. Take the minimum of the three constants.

### Why the limiting set still contains an actual vector of primitive labels

Suppose otherwise and take n increasing, fixing the size l≤r of I and the sign whose proportion tends to zero. Choose signed representatives and write y_n=(j_1/n,…,j_l/n) in the torus (R/Z)^l. By diagonal subsequence selection, for every h∈Z^l the sequence h·y_n is eventually constant rational or has denominator tending to infinity. Indeed at each stage bounded-denominator points form a finite set. Write Λ for the group of eventually constant h. It is saturated, since a bounded denominator for k h·y_n implies a bounded denominator for h·y_n for fixed nonzero k. Let W be its annihilator in the torus. In particular each standard basis vector is outside the rational span of Λ since the corresponding coordinate has order n.

Choose one sufficiently late vector y_*=y_{n_*} at which the values of all members of a fixed integral basis of Λ have stabilized. This single vector represents the eventual homomorphism on Λ. Consider the empirical measures averaging the points x y_n over x modulo n coprime to n. They converge weakly to

    (1/φ(n_*)) sum_{u mod n_* unit} Haar(u y_* + W).

Indeed for a character h whose value h·y_n has order d, the Fourier coefficient equals μ(d)/φ(d) by reduction onto the units modulo d and the Ramanujan sum. It tends to zero outside Λ and stabilizes at the required value on Λ. These are exactly the Fourier coefficients of the stated measure by character orthogonality. Trigonometric polynomial approximation gives weak convergence. In particular every open neighborhood of every point of y_*+W has positive limiting lower probability. Taking an actual stabilized vector here preserves the unit and distinctness properties.

### An odd number of jumps

Choose m∈Z^l orthogonal to Λ with each coordinate nonzero. This is possible by avoiding finitely many proper hyperplanes in the rational orthogonal space and clearing denominators. Vary along y_*+m t. Since f_a is even, invert individual coordinates to make all m_j positive, changing the corresponding signs of the representatives. All residues remain units and distinct up to sign. Write N=n_*, m=max_j m_j, attaining this at i, and write j_i for the corresponding label. Put X=exp(2πit), ω=exp(2πi/a). A factor's zeros correspond to

    ζ_N^{j_k} X^{m_k} ∈ μ_a ∖ {1}.

Each such zero is simple as a function of t.

If a does not divide N, choose X of exact order aNm with X^m=ζ_N^{−j_i}ω, possible by lifting units of Z/(aN) to Z/(aNm). Any other vanishing factor would have X^{aN m_k}=1, hence m=m_k and j_i=j_k modulo N. Exactly one factor vanishes.

If a divides N, consider X^m=ζ_N^{−j_i}ω^s for s mod a. All but at most one s make the right side have order N, and then choose X of exact order Nm. Every vanishing factor must now have X^{N m_k}=1 and hence m_k=m. Among these consider the b labels with j_k≡j_i mod N/a. Each excludes exactly one distinct s from being its zero, the s for which the input is one. Each excluded s is available, since the right side then has order N by coprimality of j_k. At these s the multiplicity is b−1. At the other available s it is b, and at least one exists since a>b+1. Take whichever is odd.

Thus the product has opposite signs in open neighborhoods of two points of the coset y_*+W. Evenness allows the changed coordinate signs to be undone on the original coset. This contradicts the limiting probability above. All thresholds in this compactness argument are qualitative.

### The irrational version

The same argument shows that for a fixed even binary step function on R/Z with exactly two irrational jumps ±θ and possibly some rational jumps, every nonempty sum modulo two of at most r distinct folded translates assumes both values on a positive proportion of the units for all sufficiently large n. At the last step choose any coordinate i and a time t with j_i/N+m_i t=θ modulo one. This t is irrational and no rational jump of another coordinate is possible. If a second coordinate equals ±θ modulo one, eliminating t makes (m_k∓m_i)θ rational. Since the slopes are positive they must agree, the plus sign holds and the two labels coincide, impossible. This version gives only fixed-support nonvanishing. The stronger rank bounds of short-signatures.md use additional estimates.

## A consequence for both kinds of Lucas roots

Fix nonzero coprime integers P,Q with Q not congruent to 2 modulo 4 and with the ratio of roots of X²−PX+Q of infinite order. Set U₀=0, U₁=1, U_{j+2}=PU_{j+1}−QU_j. Failure at n means no prime outside Δ=P²−4Q first divides U at n and does so to odd valuation. In the real odd-odd case invoke the prior theorem separately.

Fix a support bound r. Decompose G=G_n=T×A with T the Sylow 2-subgroup and A of odd order. Write T as a product of cyclic factors of orders m_i=2^{a_i}≥2 and choose b_i dividing m_i. Write D for the product of the subgroups of orders b_i. Suppose

    δ = sum_i(1/b_i − 1/m_i) < 1/2,

and some F in the binary group ring of A is nonzero on precisely one Frobenius orbit of A-characters over the algebraic closure k of the binary field. Require

    |supp F| |D| ≤ r.

Then there is a witness at every sufficiently large such n, with threshold depending only on the sequence and r. The assertion is conditional on the earlier paper proofs in [Class growth](class-growth.md) and [Polarization](polarization.md) as specified below. The sine-unit lemma itself requires neither.

For example, if A is cyclic of odd prime-power order u and 2 has order φ(u) modulo u, let F=1+h with h of order the underlying prime. It is nonzero exactly on the faithful characters, one orbit. More generally for cyclic A=C_u and m dividing u with ord_u(2)=ord_m(2) u/m, take the binary idempotent of a faithful Frobenius orbit on C_m. Embedded via the subgroup of order m in A this selects all extensions of that orbit, themselves a single orbit by counting. Its support has size at most m. Bounded rank of T suffices to choose D of bounded size by taking b_i=min(m_i,2^s) for fixed 2^s>2 rank T. The test does not establish the required sparse orbit for general odd A.

### The algebraic argument

Write B=F sum_{d in D}d. Here is the part of orbit-weight.md needed for the argument. Suppose a binary G-module V has B V nonzero. In a character space V_χ for A after extension to k, some vector x satisfies Bx nonzero. Write X_i=1+z_i for the generators z_i of T. Then k[T] is the polynomial algebra in X_i truncated by X_i^{m_i}=0. On V_χ, B acts up to a nonzero scalar by the monomial with exponents m_i−m_i/b_i by the geometric sum formula.

Order monomials by sum_i e_i/m_i and break ties lexicographically. Take the largest X^e acting nontrivially on x. Images on x of its monomial divisors are independent. In a relation, multiply by the complement X^{e−f} for the least term X^f present. Every other term vanishes by maximality or truncation. It follows that k[T]x has dimension ≥product_i(e_i+1)≥(1−δ)|T|, by the lower bound on the weight supplied by B.

If a binary row R kills V, its χ-evaluation generates an ideal in k[T] of dimension at most δ|T|, since this ideal kills x. But any element surviving projection to k[T/D] has a term with each exponent <m_i/b_i. Its least term then has weight at most δ. All monomial multiples carrying this least term to a surviving term have distinct least terms, giving dimension ≥(1−δ)|T|, impossible. Thus R vanishes after evaluation at χ and projection to T/D. The conclusion holds on the whole Frobenius orbit. Multiplication by the D-sum kills precisely the kernel of projection, by coset summation. As F vanishes off this orbit, we have shown

    R V=0  implies  B R=0.

### Arithmetic inputs

For nonreal roots let V be the orthogonal complement of the binary unit signatures, identifying functions on G with the binary group algebra in embedding order. At failure class-growth.md §1 gives a subgroup J of size ≥√n/5 and ratios of conjugate adjusted factors unramified at every finite place for every h in J. Pairing such a ratio with any unit by Hilbert reciprocity shows that its sign word belongs to V. In detail the finite local norm character is trivial on units, leaving the product of the real-place signs. Up to inversion of the indices these sign words are the (1+h)-differences of the sign of

    (P²−2Q−Q(ζ_n+ζ_n^{−1}))/R,

where R is 1, ±(2+ζ_n+ζ_n^{−1}), or −1±(ζ_n+ζ_n^{−1}) as in class-growth.md. We choose embedding indices so that the arguments are x/n. The numerator changes sign exactly at ±θ for θ=arccos(|P|/(2√Q))/π, irrational by nontorsion. The denominator adds at most rational jumps. Choose h in J avoiding ratios of the at most r support terms of B, so B(1+h) has twice as many terms. The irrational version above shows B V nonzero. The reversed sign row S^* of any unit annihilates V since orthogonality holds for every translate. The algebra gives B S^*=0, contradicting the mixed-sign lemma for the chosen sine unit, by distinctness of the support labels.

For real roots and even PQ use the ordinary unramified classes V of the real cyclotomic field. At failure class-growth.md §§1–4 gives B V nonzero by the same avoidance of at most r² ratios in J and the no-short-square lemma there. Write S for the sine unit sign row. By polarization.md §1, the difference of two real sign bits at embeddings indexed by 1 and g is a permissible functional on units modulo squares and signs. Its row is (1+g)S up to inversion or multiplication by a group element. The general annihilator there supplies three further factors 1+g. Passing to the dual class group action inverts the indices, so

    (1+g)^4 S' V = 0,

where S' is S or its reversal, and multiplication by a group element is immaterial. The following conductor details ensure this use of polarization is valid.

* We may replace n≡2 mod 4 by n/2 for the sine unit and class-group calculation, since both the real field and its Galois group are unchanged.
* If 4 divides n, the auxiliary field Q(i,ζ_n)=Q(ζ_n) is just K(i) over the real field K. It intersects the totally real ordinary Hilbert class field in K, only sign classes become squares, and splitting of the auxiliary prime ℓ gives ℓ≡1 mod n and hence ℓ≡1 mod 4. In the auxiliary-unit product the exponents t are permuted by negation, as needed for the real subfield. These replace the odd-conductor checks in polarization.md §2.
* If a divides the conductor f under consideration, our selection gives at least two distinct prime divisors of f/a. The auxiliary factors E_a(ζ_f ζ_ℓ^t) for ℓ prime to fa remain units since the relevant orders fℓ and (f/a)ℓ each have at least two distinct prime factors. The norm computation uses only the permutation of t modulo ℓ by a. Alternatively, when a divides f one may avoid this extension entirely: for any odd c prime to f the allowed unit E_c satisfies
      E_a(Z^c)/E_a(Z) = E_c(Z^a)/E_c(Z).
  Here the right side uses permitted sine units at conductors f/a and f when a divides f. Taking c representing g, the difference row is available with one extra (1+g) factor. In that variant use (1+g)^8 instead of (1+g)^4 throughout the final step, choosing g⁸ outside D for the trivial orbit.

For a nontrivial character orbit choose g in A with χ(g)≠1. The algebra then yields B(1+g)^4 S'=0 and so B S'=0, since 1+g acts invertibly on this orbit. The mixed-sign lemma contradicts this. For the trivial orbit F must be the sum of A. Then |A| and |D| are bounded, and rank T is bounded since no b_i can equal 1 under δ<1/2 and m_i≥2. Thus |T/D|→∞ with n, so choose g in T with g⁴ outside D. The row B(1+g)^4=B(1+g⁴) has twice as many distinct terms as B. Apply the mixed-sign lemma with bound 2r, choosing a accordingly from the beginning, and conclude as before. This last step uses the direct auxiliary-unit extension above.

## Relation to earlier literature

Dummit, Dummit and Kisilevsky, [arXiv:1809.02185](https://arxiv.org/abs/1809.02185), Theorem 2 and Corollary 2, prove bounded full-unit signature deficiency for a fixed prime support and fixed dyadic part, with stabilization when all prescribed odd exponents grow. In particular components of arbitrarily large Frobenius degree cannot remain missing there for the full unit group. Remark 4 asks about the much stronger constancy of circular-unit deficiency starting at the very first layer. We do not prove that. The mixed-sign lemma here is uniform in the prime support, and gives a positive proportion separately for every bounded product of distinct conjugates of a specified unit. No literature priority is claimed.

## Exact bounded-support exceptions for every fixed odd prime

In fact fix **any** odd prime a and any r≥1. For all sufficiently large n, a nonempty product of at most r distinct labels has constant sign if and only if

1. a² divides n, and
2. the labels are a union of whole fibers for G_n → G_{n/a}.

Otherwise both signs occur with proportion bounded below as before. In particular a>r suffices for the original lemma.

To see the forward implication by contradiction, when a² divides n first remove each complete fiber. Such a fiber consists of the a distinct folded labels represented by j+t n/a for t mod a, since all these labels are units and n/a>2. With ω of order a its product equals

    product_{t=0}^{a−1} E_a(Zω^t) = Z^{−a(a−1)/2}(1−Z^a)^{a−1},

where Z=ζ_n^{jx}. This has constant sign (−1)^{(a−1)/2}, proving the reverse implication as well. Removing full fibers therefore preserves the smaller of the two sign proportions.

If a nonempty remainder were to have a sign of vanishing proportion, take an infinite subsequence of such remainders in the torus proof. In the case a divides N, the cluster of size b there is never a whole set of a lifts. If a divides N exactly once, one lift would not be a unit. If a² divides N, all a lifts would be a complete fiber, already removed. Thus b≤a−1. For even b choose an excluded s with odd multiplicity b−1. For odd b one has b≤a−2 so an extra available s exists with odd multiplicity b. This is the only place the size of a mattered.

For example at n=27 and a=3 the three labels 1,8,10 have constant negative product sign. This persists at n=3^k for labels 1,n/3−1,n/3+1 for k≥3. There are other small-index exceptions. For instance n=126, a=5 and labels 1,5,25 give a constant sign, even though a does not divide n. The asymptotic qualifier is necessary.
