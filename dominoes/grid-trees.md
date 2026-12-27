# Grid spanning trees and perfect mazes

**Research draft.** This application uses the same algebraic modes as the domino problem. The signs change the final answer. The proposed all-width statement relies on [Theorem A](manuscript.md). We give separate computational checks that prove the two individual orders below using only known identities and the classical tree formula. Developed with extensive use of Astra.

Let $\tau(k,l)$ be the number of spanning trees of the $k$ by $l$ rectangular grid of vertices, with $l\ge1$. A spanning tree is a choice of edges joining every vertex, with exactly one path between any two vertices. Equivalently, open passages between neighboring cells of a rectangular array to form a perfect maze. The [OEIS grid array A116469](https://oeis.org/A116469) also records the correspondence with tilings of a $(2k-1)$ by $(2l-1)$ rectangle with a corner removed.

**Proposed minimum recurrence order in the length**

$$
2^{k-1}(3/4)^{[7\mid k]}(5/8)^{[15\mid k]}.
$$

| Width | Initial terms in expansion | Distinct bases before cancellation | Minimum order |
|---:|---:|---:|---:|
| 7 | 64 | 56 | 48 |
| 15 | 16,384 | 12,288 | 10,240 |
| 105 | $2^{104}$ | $21\cdot2^{99}$ | $15\cdot 2^{99}$ |

The order at 7 already appears in [A334002](https://oeis.org/A334002) with a generating function credited to Václav Kotěšovec. We have not established priority for the general expression or the case 15.

## How the same factors occur

The path Laplacian on $k$ vertices has eigenvalues $2-2\cos(\pi j/k)$ for $0\le j<k$ by the cosine basis. For the product graph add the eigenvalues of the two paths. By the Matrix-Tree theorem, take the product of the nonzero sums and divide by $kl$.
The two products from the axes give $k$ and $l$ since paths are trees. After reversing the first index we obtain

$$
\tau(k,l)=\prod_{j=1}^{k-1}\prod_{r=1}^{l-1}
\left(4+2\cos(\pi j/k)-2\cos(\pi r/l)\right).
$$

The inner product is a monic Chebyshev polynomial $U_{l-1}(X/2)$ evaluated at $X=4+2\cos(\pi j/k)$. With $c_j=c(j/(2k))$ from the [rectangle formula](stanley.md), $c_j^2+c_j^{-2}=X$, so

$$
\tau(k,l)=\prod_{j=1}^{k-1}
\frac{c_j^{2l}-c_j^{-2l}}{c_j^2-c_j^{-2}}.
$$

## Where cancellation occurs

Selecting the positive exponent at a subset of positions gives a coefficient of sign $(-1)^{\#\text{negative choices}}$ and common absolute value. Two choices give the same base exactly when their selected products of the $c_j$ agree. Apply Theorem A at denominator $2k$. The seven and thirty blocks are available precisely for $7\mid k$ and $15\mid k$.

The seventh map $(a,b,c)\mapsto(a+b,a+c)$ has a single pair of equal outputs, from 100 and 011. Their coefficients have opposite signs, so both disappear. Six bases remain from eight.

For the thirtieths and the shared third use $(a,b,c,d,e)\mapsto(a+c,b+d,a+b+e)$. The signed coefficient at each output, up to a common sign, is the corresponding coefficient of

$$
(1-XZ)(1-YZ)(1-X)(1-Y)(1-Z).
$$

Of 24 possible outputs, four have zero coefficient and the other 20 have coefficients $\pm1$, by multiplication. Thus 20 bases remain from 32. Disjointness of the two blocks makes the effects multiply. Every surviving base yields one pole, proving the order formula. This includes $k=1$ by the empty product.

## Direct certificates

Run `node dominoes/grid-trees.js`. At width seven the program constructs the Laplacian cofactor directly for lengths 1 through 97 and computes a 49 by 49 Hankel rank modulo 10,009. The rank is 48. The seventh identity alone gives the matching upper bound.

At width 15 the code instead reduces the signed numerator expansion in the quadratic field of $q^2$ elements for $q=1{,}000{,}171$ and $1{,}000{,}231$. Both primes are 1 modulo 30 and 3 modulo 4. Send a primitive thirtieth root to one of exact order 30 and form $X=4+z^j+z^{-j}$. The two roots of $T^2-XT+1$ are computed as pairs of residues using $i^2=-1$. The code checks the discriminants and their square roots.

All 16,384 choices are enumerated with signs. A coherent reduction exists by extending a prime of the cyclotomic field to the field containing all roots, since the roots are integral. Choosing roots in the other order at any position affects the signed sum by an overall sign only. Equal characteristic-zero bases cannot separate in the reduction. Therefore the number of reduced products with nonzero signed coefficient is a lower bound for the number of surviving bases before reduction. Both primes give 10,240. The two known thirtieth identities already supply the matching upper bound by grouping those five bits, without assuming completeness of the relation classification.

## Weighted trees

Give each edge in the width direction conductance $y>0$ and the other edges conductance one. In the Matrix-Tree product an extra constant $y^{k-1}$ comes from the first axis. In the inner product replace $X$ by $2+y(2+2\cos(\pi j/k))$. The same proof uses $c_{\sqrt y}$ instead of $c$. The [weighted support theorem](weights.md) therefore gives a proposed periodicity for the order divided by $2^{k-1}$ for every fixed conductance.
 Indeed, outside the retained positions every choice is independent, so fixing the outside choices gives a translated copy of the signed expansion, multiplied by a common sign. There is no cancellation between different copies. At a transcendental conductance the order is full. At rational conductances the [three-factor classification](three-factors.md) singles out $1/2,1,5$ for this particular cancellation mechanism. For example conductance 5 already gives a drop of at least one quarter at width six, while conductance $1/2$ does so at width twelve. Longer relations at other conductances remain possible.
