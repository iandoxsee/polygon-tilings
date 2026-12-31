# A single coefficient of the sign pairing

This is a written extension for independent review. Ian Doxsee used Astra 6.3 extensively. The only input about Lucas sequences is the [common quarter test](common-quarter.md), and the sign-pairing implication is [All levels](all-levels.md).

Take a squarefree odd level $M=\prod_{i=1}^k p_i$ where all $p_i\equiv1\bmod 4$ and $k\ge2$. Write $h_i$ for the two-part of $(p_i-1)/2$. Let $S$ be any set of odd primes absent from $M$. Write $b_i(t)$ for the nonsquare bit of $t$ modulo $p_i$, and $c_i$ for the bit that $h_i\ge8$ and 2 is not a fourth power there. Join vertices $i,j$ if $b_i(p_j)=1$. The graph is undirected by reciprocity.

Assume $c_i=1$ somewhere. Either of the following hypotheses forces the common test to succeed.

* Some two endpoints are joined by an odd number of Hamiltonian paths. Every vertex except possibly one of those endpoints has $h_i\ge 4$. The vectors $(b_i(\ell))_i$, for $\ell\in S$, are linearly independent over the binary field.
* The graph is connected. Every $\ell\in S$ has a nonzero vector $(b_i(\ell))_i$, and $h_i>2\deg(i)+4+|S|$ at every vertex.

There is no requirement that these be the only index primes. Projection from a larger odd level divisible by $M$ adds all its other prime divisors to $S$ and does not charge any exponent.

![The second panel shows a path of primes](block-reflection.svg)

## Why trees occur

Map the binary group algebra of units modulo $M$ folded by sign onto
$$
 R=\mathbb F_2[x_1,\ldots,x_k]/(x_i^{h_i}:1\le i\le k)
$$
by choosing a primitive root at each prime and sending a local generator to $1+x_i$. Since $h_i$ divides $(p_i-1)/2$, each local minus sign maps to one. Write $E_u$ for the image of the signature defined by $\lfloor ju/M\rfloor\bmod2$ on folded representatives for odd positive units $u$.

At one prime its constant term is $b_i(u)$ by Gauss's lemma. At more than one prime, setting $x_i=0$ is the fiber sum in the norm formula of [All levels](all-levels.md). It gives a difference by $p_i$ applied to $E_u$ at $M/p_i$. The convention on direction of translation does not matter here since the difference has degree-one part $\sum_{j\ne i}b_j(p_i)x_j$ in either direction.

Inductively there are no terms of degree below $k-1$ and the part of degree $k-1$ is
$$
 H=(\sum_i b_i(u)x_i)\sum_{T}\prod_i x_i^{\deg_T(i)-1},
$$
with the sum over spanning trees. Indeed the restrictions to $x_i=0$ retain just the trees with $i$ a leaf. Deleting it gives exactly the recursion, also for two vertices by immediate calculation. All monomials of degree less than $k$ omit at least one variable, so the restrictions determine them all. The formula is understood in $R$.

Failure implies $\delta_4\prod_{\ell\in S}\delta_\ell E_u^* E_u=0$ for every $u$, by translating the two rows of the sign pairing. Inversion, denoted by star, leaves the lowest homogeneous part unchanged. For $h_i=2$ the image of 4 is trivial. For $h_i\ge4$, 2 is a square modulo $p_i$. Thus the difference by 4 starts in degree four with $\sum_i c_i x_i^4$ by the fourth-power test in the cyclic local group. Thus this product has candidate lowest part
$$
       H^2(\sum c_i x_i^4)\prod_{\ell\in S}(\sum b_i(\ell)x_i).          \tag{1}
$$

## Two ways to keep one coefficient

For the first hypothesis let the endpoints be $i,j$ with $j$ the possible exception to $h_j\ge 4$, and choose $u$ nonsquare only at $i$, possible by CRT. Then the coefficient in $H$ of $Z=\prod_{v\ne j} x_v$ is one. Its degree list forces the tree to be a path with those endpoints. Choose $l$ with $c_l=1$ and columns $I$ of a nonsingular minor of size $|S|$ of the bit matrix. The coefficient of
$$
                         Z^2 x_l^4\prod_{v\in I}x_v
$$
is one. Indeed exactly $|S|$ exponents are odd. This forces the product of linear forms in (1) to supply precisely the squarefree monomial on $I$, with coefficient the determinant of that minor. The only remaining exponent at least four is at $l$, so the fourth-power term is also forced. The exponent at $l$ is at most seven, those elsewhere at most three, and the exponent at $j$ at most one if $h_j=2$. Thus all survive truncation.

For the second hypothesis take $u$ nonsquare only at one vertex. The tree polynomial is nonzero before truncation. Give the vertices weights $2^i$ and each edge the sum of its endpoint weights. Distinct edges have distinct weights, so the maximum spanning tree is unique by the exchange argument. If another tree had the same degree list it would have the same total weight. Consequently this monomial has coefficient one. The other factors of (1) are nonzero as well, hence so is their product in the polynomial ring. Its exponent at $i$ is at most $2\deg(i)+4+|S|$, so truncation loses nothing.

The [check](verify_tree.py) computes the projected sign sums directly from integers using SymPy for the small primes and CRT. In 35 cases with two or three vertices it checks the absence of lower-degree terms, the path coefficient, and the specified nonzero bit in the full product, using $|S|=k$ independent vectors in each case. These checks are independent of the tree recursion.

## A quantitative obstruction to losing half the signs

The full signature rank is hard to estimate. Here we can prove a lower bound on a quotient **and** show that a sign miss would force near half-rank on that very quotient.

Let $H_0=\prod_i h_i$, $h=\min_i h_i$, and let $V$ be the ideal of $R$ spanned by all translates of the projected $E_u$. Suppose the graph is connected and $h>k-1$. Then
$$
                        \frac{\dim V}{H_0}\ge1-\frac{k-1}{h}.
$$
In fact choose $u$ nonsquare at just one vertex. The nonzero lowest homogeneous part proved above survives because its degree is $k-1$. Take its first monomial $x^\alpha$ in lexicographic order. Multiplying $E_u$ by every monomial $x^\beta$ with $0\le\beta_i<h_i-\alpha_i$ gives independent vectors. The displayed leading term survives in each and their first monomials in degree-then-lexicographic order are distinct. Thus the ratio is at least $\prod_i(1-\alpha_i/h_i)\ge1-\sum_i\alpha_i/h_i$.

For the opposite inequality assume, as above, that some $c_i=1$ and each external prime is a nonsquare somewhere. Under a miss we have
$$
                        \frac{\dim V}{H_0}\le\frac12+\frac{4+|S|}{2h}.
$$
To justify passage to the quotient, use the full group algebra first. Vanishing of all translated pairings from [All levels, §1](all-levels.md) gives the group algebra identity $\delta_4\prod_{\ell\in S}\delta_\ell E_u^*E_v=0$ for every pair $u,v$, since its coefficients are those pairings up to an invertible translation. This identity descends under the quotient map, which respects inversion. Hence the same orthogonality holds in the smaller group algebra with the dot product on its group basis. We have not assumed that projecting a single zero dot product preserves it.

In this quotient 4 has order at least $h/4$ by the selected fourth-power test, and each external multiplier has order at least $h$. Now apply [the dimension argument](HalfSignature.lean), counting cycles separately. The displayed lower and upper bounds contradict each other for
$$
                       h>2(k-1)+4+|S|.
$$
For example if $h\ge 4k$ and $|S|=1$, the lower bound is greater than three quarters, whereas failure requires at most $1/2+5/(8k)$, strictly below the lower bound for all $k\ge2$. This argument rules out the required rank loss on the indicated quotient. It makes no claim about a uniform rank gap for the full sign space as the modulus varies.

## A chain that grows without increasing the local precision

For $D=3$ use the path
$$
 17,\ 41,\ 89,\ 569,\ 761,\ 5449,\ 5657,\ 14153,\ 19753,\ \ldots.
$$
Begin at 17 and choose each next prime larger than its predecessor, congruent to 9 modulo 16, a nonsquare at the immediately preceding prime, and a square at each earlier one. CRT and Dirichlet's theorem allow indefinite extension with infinitely many choices at each step. Reciprocity ensures that the graph is exactly a path. At 17 we have $h_i=8$, $2^4\equiv-1\bmod17$, and 3 is a nonsquare. All other vertices have $h_i=4$. The first criterion therefore applies to every prefix with at least two primes, with arbitrary positive exponents and any power of two in the all-$a$ rows of [the table](peeling.md). The list is reproduced in [audit_blocks.py](audit_blocks.py).

Compare the older projection to just one prime at the trivial binary character, as in [the one-prime calculation](../interval/binary.md). At 17 the quarter mask costs one degree, the difference by 2 costs two and the difference by 3 one more. The other $k-1$ primes cost at least one each. Thus at $k\ge5$ the total reaches the truncation length 8. At the other vertices the length is only 4. No single one of those components can certify these long paths. Other characters can still work. This comparison concerns the indicated method, not all previous sufficient tests.

[ChainCoefficient.lean](ChainCoefficient.lean) checks uniqueness of the exponent contribution in the first criterion and the path induction under the coefficient recurrence. The recurrence follows by setting the new endpoint variable to zero. Its only neighbor is the old endpoint, so the coefficient omitting the new endpoint equals the preceding coefficient omitting the old one. The formalization assumes this norm recurrence. The arithmetic and group algebra identification are written proofs.
