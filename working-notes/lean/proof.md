# A new prime at every index from 13 onward

[Lean theorem](FirstPrimes/Unrestricted.lean) · [Precise definitions](FirstPrimes/LucasTarget.lean) · [Check the scope](CheckScope.lean) · [Kernel replay](replay.txt) · [Axiom dependencies](axioms.txt)

**The result.** Let $P,Q$ be coprime odd integers with $P^2>4Q$. Start at $W_0=0$, $W_1=1$ and put

$$
W_{n+2}=P W_{n+1}-Q W_n.
$$

At every $n\ge 13$, a prime $p$ exists with all three properties below.

1. It does not divide $P^2-4Q$.
2. For every $j\ge 0$, it divides $W_j$ if and only if $n$ divides $j$.
3. Its exponent in the prime factorization of $|W_n|$ is odd.

The second property says exactly when the prime appears. Its first positive index is $n$. At index zero both divisibility statements hold. The restrictions on the coefficients matter. There is no bound on the size of $n$, the number of its prime factors or their exponents.

**Example.** Set $P=1,Q=-1$ to get Fibonacci numbers. At index 15 we have $610=2\cdot5\cdot61$. The prime 2 appeared at index 3, and 5 divides the discriminant. The prime 61 passes all three tests. At index 12 we have $144=12^2$, so every prime exponent is even. The starting index 13 is sharp for the family.

![At term 14 of a Lucas sequence the new primes 13 and 421 occur with different parities](../fibonacci/target-audit/target.svg)

## What to check first

The file [Unrestricted.lean](FirstPrimes/Unrestricted.lean) supplies the following results in the namespace `FirstPrimes.Unrestricted`. None accepts a reciprocity law as a premise.

| Declaration | What it establishes |
|---|---|
| `primitive_odd` | The three properties above, allowing either sign of $P$. The only project definition in the statement is the [recurrence W](FirstPrimes/TargetEquivalence.lean). |
| `target` | The original [Target](FirstPrimes/LucasTarget.lean), using $P>0$ and $C=-Q$ in the plus-sign recurrence. |
| `rank` | The prime divides precisely the terms at multiples of $n$ in this convention. |
| `minus_target` | Remove every prime dividing the discriminant or an earlier positive term. The remaining positive part is never a square. |
| `maximal_test` | The same test can use only the terms at maximal proper divisors of $n$. |
| `reciprocity` | The full Jacobi-symbol formula in [ExplicitComparison](FirstPrimes/ExplicitComparison.lean). |
| `fibonacci` | A product of Fibonacci numbers indexed by a finite **set** of positive integers is a square exactly when every index is in $\{1,2,3,6,12\}$ and 3 and 6 are either both present or both absent. |

There are sixteen such sets, including the empty set. To see why a large index is impossible, take the largest index in the proposed set. The theorem supplies a prime with odd exponent at that index which cannot occur in any earlier positive term. The [small cases](FirstPrimes/FibProducts.lean) finish the classification.

![Four independent choices give sixteen square products](../fibonacci/blocks.svg)

## Why the last step was difficult

The earlier proof reduced a missing prime to restrictions on signs. A square in the denominator of a Jacobi symbol allows only the values 0 and 1. A prime times a square permits more signs, but the prime constrains where they can occur. The [arithmetic reduction](comparison.md) uses floor sums to rule out these patterns. The key task was to prove that the signs computed from the Lucas numbers really equal those floor sums.

The completed Lean proof compares symmetric integer matrices. It uses ordinary quadratic reciprocity for integers and exact determinants. The original Hilbert reciprocity argument and an alternative Gauss-sum calculation remain separate arguments for human review.

### 1. An integer reciprocity law

Let $H$ be a symmetric integer matrix with odd determinant $d$. Write $q_H(z)=z^T\operatorname{adj}(H)z$. Suppose $q_H(z)$ is coprime to $d$. Write $\nu(H)$ for the number of negative entries in a real diagonalization by congruence. Define

$$
J(H,z)=\left(\frac{q_H(z)}{|d|}\right)(-1)^{\lfloor \nu(H)/2\rfloor}.
$$

[IntegralQR.compare](FirstPrimes/IntegralQR.lean) proves that **two such matrices of the same size, equal entrywise modulo four, have the same $J$**. The admissible vectors can be chosen independently. The proof allows composite determinants, shared prime factors and determinant of absolute value one.

* [Border](FirstPrimes/Border.lean) evaluates a bordered determinant. It shows that the product of two adjugate values is a square modulo $d$, so changing the admissible vector leaves the symbol unchanged.
* [Normal](FirstPrimes/Normal.lean) and [Shear](FirstPrimes/Shear.lean) choose a coordinate to delete. A change of basis by multiples of four makes the smaller determinant odd and coprime to the larger one, while preserving the comparison between the two matrices. Adjoining a line of norm one ensures that we can start even if the original diagonal is entirely even.
* If the retained block has determinant $b$, the two successive symbols are $(b/|d|)$ and $(-d/|b|)$. [SignedQR](FirstPrimes/SignedQR.lean) relates them. One correction depends only on residues modulo four, and the other is negative exactly when $b<0<d$. The first correction cancels when comparing the two matrices. The second records the change of $\lfloor\nu/2\rfloor$.
* [Inertia](FirstPrimes/Inertia.lean) proves the count is independent of the real diagonalization, and computes its change using the Schur complement. [IntegralQR](FirstPrimes/IntegralQR.lean) carries out the simultaneous induction.

### 2. From Lucas factors to matrices

Write $n=2^a m$ with $m$ odd. For $m>3$ the real traces are $\theta_j=2\cos(2\pi j/m)$ for $0<2j<m$ and $(j,m)=1$. [TraceDegree](FirstPrimes/TraceDegree.lean) constructs an integer matrix $T$ with these eigenvalues. [TracePlaces](FirstPrimes/TracePlaces.lean) pairs inverse roots of unity.

[PowerBasis](FirstPrimes/PowerBasis.lean) constructs a symmetric unimodular matrix $W$ for which $H=W(bI+vT)$ is symmetric. Here $b,v$ come from [the Lucas doubling formulas](FirstPrimes/ExplicitComparison.lean). [LucasNorm](FirstPrimes/LucasNorm.lean) proves that $|\det H|$ is exactly the required Lucas factor and each $b+v\theta_j$ is positive. The last principal cofactor is $\pm v^{k-1}$ in dimension $k$, so it is coprime to the determinant.

### 3. The local symbol and the reference matrix

For a polynomial $p$ with integral coefficients and $F=p(T)$ unimodular, compare $H$ with $HF$. On the image of $\operatorname{adj}(H)$ modulo $d$, the matrix $T$ acts as the scalar $t$ satisfying $b+vt\equiv0\pmod d$. This gives the quotient calculation directly on the matrix. [AdjSymbol](FirstPrimes/AdjSymbol.lean) proves

$$
p(t)q_{HF}(z)\equiv \det(F)q_H(z)\pmod d
$$

for the chosen coordinate vector. Taking Jacobi symbols needs no assumption about the factorization of $d$.

The reference matrix replaces $b+vX$ by $X-1$ or $-1-X$, whichever agrees modulo four. [RefNorm](FirstPrimes/RefNorm.lean) proves that the reference symbol is one. For $-1-X$ at a multiple of three, the reference determinant can be a nonunit. [UnitPoly](FirstPrimes/UnitPoly.lean) proves that the two conjugate factors then give a square at $X=-1$. This is the purpose of the extra conjugate in the numerator.

![The conjugate changes the sign at Fibonacci index 30](../fibonacci/lattice/illustration.svg)

### 4. Recovering the floor sum

Apply the integer reciprocity law to the two original matrices, then again to the two matrices multiplied by $F$. [PhaseLaw](FirstPrimes/PhaseLaw.lean) and [GlobalQR](FirstPrimes/GlobalQR.lean) cancel the determinant corrections. A real place contributes a minus sign exactly when the reference value and the unit are both negative there.

[SineUnit](FirstPrimes/SineUnit.lean) evaluates the unit at each trace by a ratio of sines. Counting the half-turns gives the floor sums, including for negative arguments and for nonunit $x$ with $m\nmid x$. [LatticeBridge.recover](FirstPrimes/LatticeBridge.lean) folds the conjugate contribution into the required interval. This proves `Reciprocity`. The previously checked implication [ExplicitComparison.target](FirstPrimes/ExplicitComparison.lean) now supplies `Target` for every index, including the small odd parts.

## A two-dimensional example at Fibonacci index 20

The calculation fits on one page. Write $20=2^2\cdot5$. The two real traces are the roots of $X^2+X-1$. In the basis $1,\theta$, multiplication by $\theta$ and the form that extracts the coefficient of $\theta$ from a product have matrices

$
T=\begin{pmatrix}0&1\\1&-1\end{pmatrix},\qquad
W=\begin{pmatrix}0&1\\1&-1\end{pmatrix}.
$

Here the matrices happen to agree. The Lucas element is $7+\theta$, the reference is $\theta-1$, and for $x=1,u=3$ the unit is $1+\theta$. Thus $H=W(7I+T)$, $K=W(T-I)$ and $F=I+T$.

| Form | First row | Second row | Determinant | Negative directions |
|---|---|---|---:|---:|
| $H$ | $(1,6)$ | $(6,-5)$ | −41 | 1 |
| $K$ | $(1,-2)$ | $(-2,3)$ | −1 | 1 |
| $HF$ | $(7,1)$ | $(1,6)$ | 41 | 0 |
| $KF$ | $(-1,1)$ | $(1,-2)$ | 1 | 2 |

In each pair the entries match modulo four. Both original forms have one negative direction. After multiplication by $F$, one is positive definite and the other negative definite. This change contributes the minus sign. We can check the answer independently. The trace is $t=-7$ modulo 41, so the numerator is $1+t=-6$. Its Jacobi symbol modulo 41 is $-1$. On the floor-sum side the representatives are 1 and 2. The only nonzero floor is $\lfloor 3\cdot2/5\rfloor=1$.

Finally $F_{20}=6765=3\cdot5\cdot11\cdot41$. The primes 3, 5 and 11 appeared at indices 4, 5 and 10 respectively. The prime 41 first appears at 20 and occurs to exponent one. [CheckScope.lean](CheckScope.lean) checks the symbol, the floor-sum sign and this witness directly.

## Verification and scope

Run the [reproduction commands](README.md#reproduce) from this directory. [CheckScope.lean](CheckScope.lean) checks both the original proposition and the expanded prime statement without auxiliary inputs. [Replay.lean](Replay.lean) asks Lean's kernel to replay project declarations against their external dependencies. The [axiom audit](axioms.txt) and [printed types](statements.txt) answer different questions. The first identifies logical dependencies, while the second exposes the exact hypotheses.

The main result uses the coefficient class stated above. Separate Pell results with even first coefficient fall outside it. The proof assistant checks this formal argument. Priority, the interpretation of the literature and the exposition of other proofs remain matters for independent review.

Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex assisted with arguments, Lean formalization, verification and exposition.
