# One global square test for Lucas witnesses

**Proof draft for review.** Our target is a first prime outside the discriminant occurring to odd order at every index above 30. There is an exact way to study the same question at every index, including the real cases where all the sign tests can agree. It uses the fact that a first prime singles out just one conjugate factor at a time.

**What this achieves.** Every nonempty group of factors detects the same event in a suitable field. In particular a quartic suffices, and we can trade the degree of the polynomial against the degree of the field. **What is open.** We cannot yet rule out admissible rational parameters on those curves as the field varies. The reduction by itself adds no indices to the verified range of the earlier drafts.

![A witness occupies one coordinate at each place. Grouping pairs of columns retains that information.](block-dichotomy.svg)

## 1. The dichotomy

Use $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$ for coprime nonzero integers $P,Q$ with $\Delta=P^2-4Q\ne0$ and nontorsion root ratio. A witness at $n$ is a prime outside $\Delta$ first dividing $U$ there with odd valuation. Take **any $n>12$**, let $q$ be its largest prime divisor and put
$$
 K=\mathbb Q(\zeta_n)^+,\qquad G=(\mathbb Z/n)^\times/\{\pm1\},\quad
 \eta_i=\zeta_n^i+\zeta_n^{-i},\qquad D_i=P^2-Q(2+\eta_i).
$$

Choose **any** subgroup $H$ of $G$. Put $F=K^H$ and define one element per coset by
$$
                  B_{iH}=\prod_{j\in iH}D_j=N_{K/F}(D_i).
$$
For a number field $F$ let $E(F,S)$ be the compositum of quadratic extensions of $F$ unramified at all finite places except possibly those over rational primes in $S$. We include $F$ itself and impose no condition at real places.

**Theorem.** In the square-class group of $E(F,\{2,q\})$ the classes of the $B_{iH}$ have rank
$$
 \begin{cases}
 0 &\text{if a witness is missing},\\
 [F:\mathbb Q] &\text{if a witness exists}.
 \end{cases}
$$
In particular **any one nonempty subset product** is square in that field exactly when a witness is missing. A ratio of two different blocks has the same test as their product.

There is no need to construct this compositum. For $x\in F^\times$,
$$
 x\in E(F,S)^{\times2}\quad\Longleftrightarrow\quad
             v_{\mathfrak l}(x)\text{ is even at every }\mathfrak l\nmid S
             \qquad (2\in S).
$$
Indeed a quadratic extension at odd residue characteristic ramifies exactly at odd valuation. Finite unramified extensions remain unramified in a compositum. Finiteness here follows from the usual square-class calculation. Taking half the divisor away from $S$ gives a class killed by two in the $S$-ideal class group, with kernel the $S$-units modulo squares. Both groups are finite by class group finiteness and the unit theorem. Thus we can instead use a finite set of twists over $F$.

### Proof

Pairing opposite roots gives $C_n=\Phi_n(\alpha,\beta)=\prod_iD_i$ for the roots $\alpha,\beta$ of the characteristic polynomial. We recall the [order argument](comparison.md#1-isolate-first-appearances). A prime $l$ of $C_n$ avoids $Q$, and the reduction of $\alpha/\beta$ has order $n/l^{v_l(n)}$. This follows by removing the $l$-power in the cyclotomic polynomial modulo $l$. Frobenius fixes or inverts the ratio, so the order divides $l-1$ or $l+1$. For odd $l\mid n$ smaller than $q$, that order would be divisible by the larger odd prime $q>l+1$. Two has first index at most three if it ever occurs, by the recurrence modulo two. At $l\nmid 2n$ the order is $n$, so $l\nmid\Delta$, and its valuation in $C_n$ equals its valuation in $U_n$ by the cyclotomic product. Conversely a witness has order $n$ by the distinct-root formula, hence lies outside $2n$ and occurs in $C_n$.

A prime of $C_n$ singles out a unique prime ideal of $K$ dividing $D_1$ above it. Indeed $Q$ is a unit there and $\eta_1$ must reduce to $P^2/Q-2$. Since $\mathcal O_K=\mathbb Z[\eta_1]$, the ideal is unique with residue degree one. The valuation there is therefore the entire rational valuation of $C_n$. The same holds separately for every conjugate. Without a witness, this proves even valuations outside $2q$ for each factor, hence for each norm.

With a witness $\ell$, we have $\ell\equiv\pm1\bmod n$. It splits completely in $K$. The selected prime ideals for the different $D_i$ are **distinct**, since the roots of unity retain order $n$ and two equal traces identify the same opposite pair. Thus over $\ell$ the valuation matrix is an odd multiple of a permutation matrix. Norming to $F$ groups rows and columns into $H$-orbits. For a given block and a given place below its selected orbit the norm valuation equals the sum for a single representative $D_i$ over the places of that orbit. Just one summand is odd and the rest are zero. Different blocks give different places. These parities persist in $E(F,\{2,q\})$ by unramifiedness. Any nonempty product has an odd coordinate, as asserted.

## 2. A single quartic shape for odd and doubled indices

For odd $N>30$ take $n=N,2N$ with $s=1,-1$ respectively. The real fields coincide and the traces at $2N$ are the negatives of those at $N$ up to relabeling. Use traces at $N$ below and set
$$
 z=s(P^2/Q-2),\qquad E=E(\mathbb Q(\zeta_N)^+,\{2,q\}).
$$
Take **any four distinct** trace indices $I$ modulo sign. The theorem for $H=1$ says
$$
 \text{failure at }n\quad\Longleftrightarrow\quad
             y^2=\prod_{i\in I}(z-\eta_i)\quad\text{for some }y\in E.
$$
The common scalar $(sQ)^4$ is a square. The quartic has distinct roots, so this is a genus-one curve with a point at infinity. The rational abscissas to exclude are exactly those with
$$
 z\notin\{-2,-1,0,1,2\},\qquad
 \left|\operatorname{num}(2+sz)\right|\text{ a perfect square}.
$$
Use reduced fractions with positive denominator. For sufficiency take $P$ the positive square root of the absolute numerator and give $Q$ the signed denominator. The five exclusions correspond to zero first coefficient or torsion because a rational trace of a root of unity is an integer between $-2$ and $2$, and all five occur.

For example $N=607$ has 303 trace classes. A witness gives 303 independent classes in $E$, while a single square product of four classes there would imply failure. For $N=667=23\cdot29$ there are 308 classes. Take the order-two subgroup that is trivial modulo 23 and acts by both signs modulo 29. Two distinct blocks give a quartic over a field $F$ of degree 154 before adjoining radicals. A subgroup of order 14 in that same inertia group instead gives two blocks of total degree 28 over a field of degree 22 before adjoining radicals. These examples describe equations, not proofs of exclusion.

**Cost of the reduction.** At $F=\mathbb Q$ we recover the original norm question up to the allowed primes. At $F=K$ we reduce the degree of the equation but enlarge the coefficient field. Even at a fixed $N$, a single quartic may have many points over $E$. The constraint that the abscissa be rational matters. We do not infer finiteness from genus one.

## 3. Keep only the largest prime in the field

Here the two blocks can absorb arbitrarily many other primes and arbitrary exponents. Suppose the largest prime divisor satisfies $q\ge5$, $n=q^e m$, $q\nmid m$. Use **only**
$$
 F=\mathbb Q(\zeta_q)^+,\qquad \xi_i=\zeta_q^i+\zeta_q^{-i}.
$$
For $i$ prime to $q$ put $k_d=n/(qd)$ and
$$
  B_i=\prod_{d\mid\operatorname{rad}(m)}
       \left(V_{2k_d}-Q^{k_d}\xi_{i/d}\right)^{\mu(d)},
  \qquad V_j=\alpha^j+\beta^j.
$$
Division in the subscript takes place modulo $q$. These are the blocks of §1 for restriction to $F$. Indeed, choose lifts $j\equiv i\bmod q$ of the primitive classes at $n$. This fixes a sign. Remove the nonunits by inclusion-exclusion. For $d\mid j$ the corresponding roots $\zeta_n^j$ before filtering are exactly the $k_d$ roots of $X^{k_d}=\zeta_q^{i/d}$. Multiply $\alpha-\beta X$ and then the factors for the inverse roots. This gives the displayed expression. Nontorsion prevents zeros.

**A common exact test.** At every such $n$,
$$
    \text{failure}\quad\Longleftrightarrow\quad
          B_1/B_2\ \text{is square in }E(F,\{2\}).
$$
The two classes $1,2$ are distinct up to sign. The only place over $q$ in $F$ is totally ramified, so the two conjugates have equal valuations there. This drops $q$ from the allowed set. In particular the field in this test depends only on $q$. For $n=pq$ the two terms in a block are visible directly:
$$
      B_i=\frac{V_{2p}-Q^p\xi_i}{V_2-Q\xi_{i/p}}.
$$
At $n=q$ the block is just $V_2-Q\xi_i$. Thus the prime and composite questions share one ratio test. The varying support enters the arguments of the recurrence and the product.

### Removing the allowance at two

For $Q\not\equiv2\bmod4$ and $n=N$ or $2N$ with $N$ odd as in §2, we can do better. Label at $N$ as there, so that $D_i=P^2-2Q-sQ\eta_i$ and now label blocks at $q$ using reduction from $N$. Relabeling only permutes the pairs. Put
$$
 R_i=\begin{cases}
 1& PQ\ \text{even},\\
 1+c\eta_i& PQ\ \text{odd},\quad c=\pm1,\quad c\equiv sQ\bmod4 .
 \end{cases}
$$
Let $A_i$ be the block norm of $D_i/R_i$ to $F$. Then for any two distinct block labels $i,j$ modulo sign,
$$
  \text{failure}\quad\Longleftrightarrow\quad
  F(\sqrt{A_i/A_j})/F\text{ is unramified at every finite place},
$$
allowing the trivial extension.

For the proof, a prime dividing a reference factor forces the reduced order of $\zeta_N$ to divide 3 or 6. Only $q$ is possible since $N>30$ is odd and removing any smaller prime power leaves a multiple of $q$. In particular the reference has no valuation at a witness. The same exclusive odd coordinate proves the reverse implication. Under failure the quotient has even valuations away from two, again using the unique place over $q$. At two the factors are units. Modulo four each $D_i/R_i$ is a common scalar times a unit square. Indeed for $4\mid Q$ use $P^2$, for odd coefficients use $-1$, and for even $P$ use $-Q(2+s\eta_i)\equiv -sQ(2+\eta_i)\bmod4$ with $2+\eta_i=\eta_{i/2}^2$ and $2-\eta_i\equiv-(2+\eta_i)\bmod4$. Norms preserve these congruences and the scalars cancel. A dyadic unit square modulo four gives a split or unramified quadratic algebra by dividing out the square and using $X^2+X-a$ for $1+4a$. This proves the claim.

The same argument works for **any intermediate field $F\subseteq K$** and two blocks related by an element of inertia at $q$. Such an element fixes every place above $q$, giving cancellation there. In particular the two-block quartic in §2 at 667 can use this refined test. If the adjusted signs agree, the quotient is totally positive, so its quadratic extension also splits at every real place. No assumption on the class number was needed to state or prove the equivalence. Proving that a given quotient cannot define such an extension is a separate problem.

## 4. Where to focus

The [sampling proof](index-reduction.md) reduces the uniform index-31 goal to squarefree indices and 28 exceptional bases. Assuming the [earlier base proofs](last-four.md) and [coverage through 606](matched.md#3-extending-the-universal-positions), it suffices to take odd squarefree $N>606$ at both $N$ and $2N$. The [earlier squarefree argument](squarefree-complete.md) and Granville's Theorem 3 cover $Q\equiv2\bmod4$ there. The [odd-coefficient Lean theorem](../../lean/proof.md) also covers real roots with both coefficients odd. All remaining rows fit the last equivalence of §3.

The precise common target is to exclude the trivial class **and** the nontrivial everywhere-finitely-unramified classes for the adjusted ratio. A way to attack both together is to work with the finite twists over $F$, retaining the rational abscissa and the simultaneous equations for all conjugates. At one extreme the number of branches is four. At the other the arithmetic of the field only depends on $q$. Neither extreme has a known uniform exclusion here.

For real roots with even $P$ or $4\mid Q$, the signs already agree. Even perfect separation cannot finish this row. The [local examples](local-limits.md) and [neighbor congruence](block-neighbors.md) explain why more fixed local tests can miss it too. Any proposed general method should first handle this row with no rank assumption, including a single prime $q$.

## 5. Checks and limits

[BlockDichotomy.lean](BlockDichotomy.lean) proves the group and parity implications, including preservation of an exclusive coordinate under arbitrary disjoint grouping. The valuation version works directly with the family of places outside the allowed set. The proof assumes that witnesses supply the exclusive valuations and that absence gives even valuations. The arithmetic, field theory and identification of the blocks are paper arguments. Replay from the Lean project with `lake env lean -DwarningAsError=true ../lucas-frontier/sieve/BlockDichotomy.lean`. Lean 4.24.0 reported only standard axioms for nine declarations.

Run `python3 audit_block.py` with SymPy. In 1,060 sequence-index cases from 13 through 65, it compares the definition using earlier terms to the norm test, including five misses. It checks 2,018 witness reductions, using the trace recurrence even for primes congruent to minus one. The calculation at 607 is described in the companion note. These checks do not prove a claim at arbitrary indices.

This uses standard cyclotomic and algebraic number theory, including the real cyclotomic integer basis, norms of ideals and quadratic ramification. See Washington, *Introduction to Cyclotomic Fields*, Chapters 1–2, and Neukirch, *Algebraic Number Theory*, Chapters I–II. The [relative descent](orbit_index.md), [class growth](class-growth.md) and [quartet method](half.md) motivated the formulation. No novelty claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the research, checks and exposition.
