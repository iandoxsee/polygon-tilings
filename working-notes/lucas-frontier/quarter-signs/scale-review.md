# Which parts of the descent could cover every index above 30?

[Exact square criterion](squarefree-frontier.md) · [Uniform tail](price-review.md) · [Current census](index-census.md) · [Local theorem](local-quartet.md) · [Terminal density](finite-density.md)

The target says that for **every** admissible coefficient pair and every index above 30 at least one new prime away from the discriminant occurs to odd order. To rule out one failed index by the quartet argument, one needs a successful choice at the relevant center, with the starting arithmetic, local branches, global division, synchronization and terminal obstruction on compatible data. A density among choices for a given index answers a different counting question from a density among indices.

## 1. A limitation of the small-order estimate

Write $f(N)=\operatorname{ord}_{\pm N}(2)$ for odd $N>30$. The power-saving range of the five-center terminal estimate is $N\ge 2^{(1/2+\delta) f(N)}$, for fixed $\delta>0$. Even the larger set
$$
                    2^{f(N)}<N^2
$$
contains only $X^{o(1)}$ conductors up to $X$. This is a limitation on using this particular estimate for coverage. It does not bound the number of conductors where the terminal vectors actually work.

**Proof.** Each $N$ divides one of $2^j\pm1$ for $1\le j<2\log_2 X$. There are $O(\log X)$ such integers, all at most $X^2+1$. For every $\epsilon>0$ their divisor counts are $O_\epsilon(X^{2\epsilon})$ by the elementary divisor bound. Since $\epsilon$ is arbitrary this proves the claim.

This stays true even after crediting each eligible $N$ with **every index with the same odd prime support**. Indeed the number $k$ of available primes including 2 is $O(\log X/\log\log X)$ by the factorial lower bound on a product of distinct primes. The exponent vectors have total at most $L=\lfloor\log_2 X\rfloor$. Their number is at most $\binom{L+k}{k}\le(e(L+k)/k)^k=X^{o(1)}$ uniformly. Multiplying the two bounds proves the assertion.

[Exact counts](audit-scale-supports.txt) · [Code](audit-scale-supports.py)

Here the test is applied to the product $N$ of the **distinct odd primes** of the index, with $N>30$. The last column grants every possible exponent lift. It counts eligibility for the relaxed inequality, irrespective of all other hypotheses.

| Limit | Eligible squarefree odd supports | Indices with such support |
|---:|---:|---:|
| 1,000 | 33 | 141 |
| 100,000 | 140 | 1,897 |
| 1,000,000 | 235 | 4,996 |
| 1,000,000,000 | 770 | 55,795 |

The program enumerates squarefree divisors of $2^j\pm1$ and deduplicates them. A separate sieve of the odd radical of every integer through one million and direct doubling check reproduce the counts. Supports up to 30 and all other methods are outside this table. The local injectivity theorem at the odd centers does **not** need the small-order inequality.

## 2. Testing a proposed implication

[Code](audit-scale-signs.py) · [Outputs](audit-scale-signs.txt) · [Earlier independent torsion audit](quartet-torsion.md#4-computation)

Full local injectivity together with a nonzero terminal vector does not imply that real signs recover every local correction modulo the diagonal. The script checks two controls with distinct labels, within-orbit pairings, full circular digit rank, injectivity at every place and a nonzero terminal vector.

| Prime | Center | Labels | Sign rank | Required |
|---:|---:|---|---:|---:|
| 41 | +1 | 1, 2, 7, 11 | 1 | 2 |
| 127 | −1 | 1, 2, 6, 12 | 15 | 16 |

At 41 the earlier modulo-eight audit already found a surviving discrepancy. The additional local check shows explicitly that local digit loss cannot explain this example. Neither example is a Lucas counterexample.

The narrower family $(1,2,c,4c)$ deserves a separate conjecture. Over all primes from 31 through 599 with at least two places and full circular digit rank, the script checked every valid $c$ modulo sign at both odd centers. Across 37 primes, all 10,566 tests attained the required sign rank, with 10,194 also having a nonzero terminal vector. The script computes least-root masks from the global signatures and cross-checks them from the ordering of real conjugates. These are correlated tests with repeated prime and quartet data. The restriction to full digit rank is particularly important since all 21 gaps in the 31–1,000 census stop at a unit rank test in the baseline methods. This scan does not settle those gaps or supply the other Lucas hypotheses.

## 3. A sufficient condition allowing isolated losses

[Lean implication](IsolatedLoss.lean) · [Kernel replay](isolated-loss-checks.txt) · [Terminal identities](two-step.md#1-a-new-connection-through-the-middle-label)

Take a path of consecutive spectators in a doubling orbit, with vertex indices $0,\ldots,m+2$. A start $i$ uses labels $1,2,c_i,c_{i+2}$. As in the two-step argument, put $v_j=\operatorname{tr}((x+x^2)x_{c_j})$, where $x=x_1$. There is one orbit constant $H$. If every accepted start has both terminal vectors zero, it imposes
$$
                   v_i=v_{i+2},\qquad v_{i+1}=H .
$$
Suppose the first and last starts are accepted, no two rejected starts are consecutive and some two consecutive starts are accepted. Then **all vertices have value $H$**, for either parity of path length.

Indeed, at a rejected start $i$ the two neighbors are accepted. Their middle equalities give $v_i=H=v_{i+2}$. Hence period two holds everywhere. Two consecutive accepted starts pin both parities. The standalone Lean file verifies this implication for arbitrary vertex values, with the two-step rule as an explicit hypothesis.

Consequently, whenever a path contains a pair of adjacent vertices with unequal values, this acceptance pattern forces a successful joint test there. One can also use the condition on each spectator path in the [sign graph](sign-graph.md). On a complete orbit cut the cycle wherever convenient, and on the anchor orbit omit the two anchors. Positive rank of the paired differences supplies an unequal adjacent pair. The result tolerates missing tests in unknown positions. Proving that arithmetic supplies such acceptance patterns remains open.

## 4. The obstruction to target

At a squarefree base the [exact criterion](squarefree-frontier.md#the-general-reduction) fixes the one possible correction and the sign. For a failure the homogeneous cyclotomic factor has the form
$$
 \prod_{j\bmod \pm 1}\big(P^2-(2+\zeta^j+\zeta^{-j})Q\big)=a y^2 ,
$$
where the product uses primitive labels and $a$ is a signed correction. Write $d=\varphi(n)/2$. Dividing by $P^{2d}$ puts a rational point with $x=Q/P^2$ on the corresponding curve $\prod_j(1-(2+\zeta^j+\zeta^{-j})x)=a z^2$. The reduced denominator of $x$ is a square. At 30 the degree is four and the genus is one. For every $n>30$ the degree is at least six and the genus at least two. This explains a change in the finiteness argument at 30. It does not show emptiness, since even high-genus curves may have rational points. In particular the untwisted curve has $(0,1)$, which does not come from an admissible pair.

The [uniform tail and finite-exception argument](granville-proof.md) and the [effective reduction](effective-granville.md) already control infinity in the index. The unsolved step is exclusion of individual admissible rational points. A useful test of a proposed proof is whether it gets past a genuine starting rank defect, for example at $679=7\cdot97$, with an argument that applies to a variable conductor. Proving more sign tests under full digit rank alone cannot remove that dependency.
