# Rooted forests at rational weights through five positions

**Proposed theorem for independent review.** For each positive rational component weight $\lambda$, distinct subsets of the rectangular [rooted-forest modes](curves.md#2-a-different-model-from-graph-enumeration) with symmetric difference at most five give distinct products. In particular the minimum order for a strip of $k\le5$ rows is $2^k$ at every positive rational weight. At larger widths the restriction on symmetric difference still applies. We used Astra extensively in these proofs and computations.

~~~text
5 different positions → a 3 versus 2 balance of logarithms
                     → only λ = 1 or 2
                     → conjugate averages leave λ = 1 with six possible anchor orders
                     → a geometry-of-numbers bound and finite residue tests
                     → no such balance
~~~

Use the [three-position argument](curves.md#3-how-often-can-the-order-drop) and the [four-position theorem](forest-four.md) for smaller supports. Write $z=\exp(2\pi i u)$ with $0\le u<1/2$ rational. The two reciprocal branches satisfy

$$
y+y^{-1}=4+\lambda-z-z^{-1}.
$$

Suppose that five different positions admit a choice with $\prod y_i=1$.

## 1. Finding an angle of small order

By the [finite valuation argument](curves.md#3-how-often-can-the-order-drop) the weight must be an integer. At all embeddings the absolute logarithms of the branches are in $[L,U)$ with $L=\operatorname{arcosh}(1+\lambda/2)$ and $U=\operatorname{arcosh}(3+\lambda/2)$. We have $U\le2L$, so the logs balance three against two. For $\lambda\ge3$ already $3L>2U$ at 3, and $U-L$ decreases while $L$ increases. Thus $\lambda=1$ or 2.

Put $c=17/10$ for weight 1, $c=5/4$ for weight 2, and

$$
f(u)=\left|\frac{\operatorname{arcosh}(2+\lambda/2-\cos(2\pi u))}{L}-c\right|.
$$

Subtract $c$ from each of the five normalized magnitudes. Their signed sum now has absolute value $c$, since the signs have imbalance one. Hence the sum of $f$ over the five positions is at least $c$ at every embedding.

For a root of order $m$, averaging its contribution over the Galois group gives the mean $A_m$ over reduced residues divided by $m$, including $u=0$ for $m=1$. The point of order 2 is excluded. The following upper-bound check is independent of the board width.

| Weight | Orders where $A_m<c/5$ was not obtained |
|---:|---|
| 1 | 1, 12, 15, 20, 21, 28 |
| 2 | 1 |

At weight 2 the contribution of order one equals $c/5$ exactly and the other positions give strict inequalities. This is impossible. At weight 1 designate a position of one of the six listed orders as the anchor, of order $a$.

### Checking the averages

Let $I=\int_0^1 f(u)\,du$. The normalized expression inside the absolute value has derivative of magnitude at most $2\pi/(L\sinh L)<6$. On the first half period its derivative rises and then falls. Indeed the sign of its second derivative is the sign of $A v-v^2-1$ where $A=2+\lambda/2$ and $v=\cos(2\pi u)$. The total variation of the derivative over the circle is at most 24 before the absolute value. The two corners add at most 24. The trapezoidal mean on $d$ equal intervals therefore differs from $I$ by at most $6/d^2$. This follows by integrating the second derivative measure against the local error kernel $(u-u_0)(u_1-u)/2$ on each interval. Möbius inversion now gives

$$
|A_m-I|\le\frac6{\varphi(m)}\sum_{d\mid m}\frac1d
\le\frac{6m}{\varphi(m)^2}.
$$

For $m\ge100000$ use $m/\varphi(m)\le3m^{1/10}$. At each prime $p\ge11$ we have $p/(p-1)\le p^{1/10}$, and the product of the extra ratios at $2,3,5,7$ is below 3. Thus the last bound is at most $0.0054$.

The [integer checker](forest-average.py) uses 8,192 intervals, enclosing values by a derivative allowance and Taylor bounds with integer arithmetic. Floating point only proposes the endpoints of intervals for inverse hyperbolic cosines. The inequalities are checked by substituting into the hyperbolic cosine. The bound on $\pi$ used there is $3.141592653589<\pi<3.141592653590$. It finds $I\le0.311952$ and $I\le0.186822$ respectively. For $m<100000$ the same estimates suffice in most cases. The program sums the upper bounds over primitive residues for every remaining $m$.

## 2. A width-independent bound for the other orders

Let $n$ be the lcm of all five orders and $N=n/a$. Choose a small integer $d$ as in the table below. Write the other four roots as $\zeta_n^{j_i}$, $1\le i\le4$. In $\mathbb Z^4$ use the lattice of vectors congruent to a multiple of $d(j_1,\ldots,j_4)$ modulo $N$. Since $\gcd(N,j_1,\ldots,j_4)=1$, its determinant is $N^3\gcd(N,d)$. Minkowski's convex body theorem for the Euclidean ball gives a nonzero vector $w$ with

$$
\|w\|^4\le (32/\pi^2)dN^3.
$$

Write $w_i\equiv dhj_i\bmod N$. Replace the four arguments $z_i$ by $z_i X^{w_i}$. Hold the anchor argument fixed. Take the product over all 16 choices of the other branches of $y_0\prod_{i=1}^4 y_i-1$, with one anchor branch $y_0$ fixed. This is a Laurent polynomial in $X$ by symmetry in each reciprocal pair.

The polynomial is nonzero. Otherwise a choice of analytic branches has identically constant product. At a position of maximum $|w_i|>0$ the nearest discriminant zeros outside the unit circle have radius
$\exp(\operatorname{arcosh}(3/2)/|w_i|)$,
coming from $z_i X^{w_i}+(z_i X^{w_i})^{-1}=3$. They are simple and no other position shares one. Indeed the other branch value 7 is farther away, smaller exponents require larger radius, and equal absolute exponents would require equal or inverse $z_i$. Continuation around one such point exchanges exactly one branch, impossible for a constant nonzero product.

At infinity a changing pair has growth exponents $w_i,-w_i$, and a fixed pair contributes zero exponents. Thus the pole order of the whole polynomial there is bounded by
$\frac12\sum_{\epsilon\in\{\pm1\}^4}|\epsilon\cdot w|\le8\|w\|$
by Cauchy–Schwarz. The same bound holds at zero. There are at most $16\|w\|$ distinct nonzero zeros.

On the other hand, each $X=\zeta_N^l$ for which $\gcd(1+adhl,n)=1$ gives a zero. Raising to $1+adhl$ realizes exactly these arguments while fixing the anchor argument. If the anchor branch changes, invert all five branches. For each prime dividing $N$ and not dividing $ad$ we lose at most one residue class of $l$. No other prime causes a loss. Consequently

$$
N\le \frac{16^4\cdot32}{\pi^2}\,d
\prod_{\substack{p\mid N\\p\nmid ad}}\left(\frac p{p-1}\right)^4 .
$$

For each possible number of primes in this product, take the smallest permitted primes to bound the right side from above and $N$ from below. Stop when the lower bound exceeds the upper and the next prime is above seven, since the lower then grows faster. The [bounds checker](forest-bounds.py) uses $\pi>3.14$.

| Anchor $a$ | $d$ | Bound rounded up | Range checked |
|---:|---:|---:|---:|
| 1 | 6 | 18,416,555 | 19,000,000 |
| 12 | 1 | 3,069,426 | 3,200,000 |
| 15 | 2 | 2,514,474 | 2,600,000 |
| 20 | 3 | 3,771,711 | 3,900,000 |
| 21 | 2 | 3,313,600 | 3,500,000 |
| 28 | 3 | 5,937,613 | 6,100,000 |

## 3. Testing one other order at a time

Put $D(z)=(5-z-z^{-1})^2-4$. The product $D(z_0)D(z_i)$ must be a square in $\mathbb Q(\zeta_n)$. Indeed in the splitting field over that field, an automorphism inverts a subset of the five chosen branches. By positivity that subset itself has product one. There is no proper nonempty subrelation by the earlier results. Thus all radicals have the same sign character.

For any other order $m$, write $M=\operatorname{lcm}(a,m)$. Then $M/a\mid N$. If $Y^2=D(z_0)D(z_i)$ as above, every quotient $\sigma(Y)/Y$ already lies in $\mathbb Q(\zeta_M)$, by commutativity of the cyclotomic Galois group. Thus the nonzero reductions of $Y^2$ at a fixed prime over $\ell\equiv1\bmod M$ have constant quadratic character across its conjugates. Moreover for automorphisms fixing the anchor the same test works on $D(z_i)$ alone, since the **quotient** of conjugates of $D(z_i)$ is a square in the smaller field.

The [large checker](forest-anchor.cpp) loops over $M/a$ through the indicated range and all $m$ giving this $M$. It requires $M>200$. We may take the other root to be a standard primitive $m$th root by conjugation, since this test requires only the anchor order. At primes $\ell\equiv1\bmod M$ test powers $j\equiv1\bmod a$ coprime to $M$. Two different nonzero characters suffice to discard the order. The cutoff on the number of tests is a search limit. Any unresolved order is printed and must be retained. All six runs finish with empty standard output.

For $M\le200$ the [small checker](forest-small.py) takes the anchor to be the standard primitive root and tests all other arguments modulo inversion, using the product of the two discriminants. Its remaining arguments include the anchor itself.

| Anchor order | Surviving arguments modulo one, up to inversion |
|---:|---|
| 1 | $0,1/6,1/5,1/4,1/3,2/5$ |
| 12 | $1/12,5/12$ |
| 15, 20, 21 or 28 | The anchor only |

Only the first list is large enough. At the prime 7,561 use 4,582 for the primitive 60th root. The six respective branch values 5,361, 215, 5,791, 5,541, 90 and 6,666 give **64 distinct subset products**. Taking the opposite quadratic root at any position inverts that value, preserving injectivity. A coherent reduction exists since the roots are algebraic units. This eliminates the final case.

## Reproduction

From the repository root use Python 3 with SymPy and a C++17 compiler supporting unsigned 128-bit multiplication. Leave assertions enabled. The large checker prints progress and completion on standard error. Check for six completions and no surviving triples on standard output.

~~~sh
python3 dominoes/forest-average.py
python3 dominoes/forest-small.py
g++ -std=c++17 -O3 dominoes/forest-anchor.cpp -o forest-anchor
python3 dominoes/forest-bounds.py | while read a d bound stop
do
  ./forest-anchor "$a" "$stop" || exit 1
done
~~~

The reduction and its code require independent review. They make no claim for rational-weight relations of six or more distinct positions, or for arbitrary irrational weights.
