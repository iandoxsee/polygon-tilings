# The number of negative signs may grow with the conductor

**Draft for review.** Keep the setting and conclusions of [the sparse-signature test](sparse-signatures.md), writing $d(n)$ for the least **positive** number of negative real embeddings among all units at conductor $n$. In both the single-sequence conclusion for $Q\not\equiv2\pmod4$ and the two-sequence conclusion for $Q\equiv2\pmod4$, replace the fixed upper bound on $d(n)$ by
$$
 d(n)\ \le\ c\,\frac{\log n}{\log\log n},
$$
where $c>0$ is sufficiently small depending on the fixed sequence or pair. For a fixed sampling prime use the test at the sampled index. The result is complementary to [the first-jump bound](first-jumps.md). Here there is no constraint on how many sign patterns are missing.

**Mechanism.** Move the input just enough to cross the irrational boundary in one coordinate. Any other coordinate changing at the same time must hit a small target. A short integer relation between the coordinates would defeat a naive area estimate. But then the two boundary positions would have to satisfy a very accurate rational relation. A lower bound for linear forms in logarithms prevents this.

![A simultaneous shift crosses just one boundary.](growing-signs.svg)

## 1. The quantitative interval statement

Write $F$ for the binary sum of the centered interval indicators in the [interval lemma](sparse-signatures.md#1-an-interval-lemma-for-arbitrary-conductors), allowing fixed rational step discontinuities as well. Take the irrational endpoints from the Lucas problem, so the exponentials $e^{2\pi i x}$ are algebraic. As before, 1 and the positive irrational endpoints are rationally independent. In particular for any chosen positive irrational endpoint $x$ and any boundary $y$, positive or negative, there are fixed $C>0$, $\kappa\ge1$ with
$$
  \|s x-r y\|\ge C B^{-\kappa}
  \qquad(0<|r|,|s|\le B)
$$
unless the left side is zero. Here double bars denote distance to the nearest integer. This follows from the Baker–Wüstholz theorem on nonzero linear forms in logarithms of fixed algebraic numbers, taking branches $2\pi i x,2\pi i y$ and using $\log(-1)$ for the nearest integer correction. Omit zero logarithms. There are only finitely many boundaries. The only exact relations are $y=\pm x$ and $s=\pm r$ with matching signs, taking the boundary representatives modulo one.

We prove that for all large $n$, every nonempty sum
$$
 \sum_{i=1}^k F(a_i j/n)\pmod2,\qquad
 k\le c_0\log n/\log\log n
$$
is nonconstant on the units $j\bmod n$ if the $a_i$ are units distinct up to sign. It suffices to take $c_0=1/(10(\kappa+2))$. Put $B=(\log n)^4$, $\eta=B^{-\kappa-2}$. All constants in the proof are independent of the multipliers.

## 2. A shift with controlled size

As $j$ runs through distinct even integers in $[0,n)$, put $(a_i j/n\bmod1)_i$ in boxes with $\lceil 2/\eta\rceil$ equal subdivisions per coordinate. There are fewer boxes than points, since the logarithm of the box count is at most $(0.4+o(1))\log n$. Subtraction gives a nonzero shift $h$ modulo $n$, even when $n$ is even, such that every signed residue of $a_i h$ has magnitude at most $\eta n/2$. Multiply $h$ by a positive integer until the largest such magnitude $W$ first reaches $\eta n/2$. There is no wrap before this step and $W\le\eta n$. Relabel and change the sign of the shift to take $a_1h=W\bmod n$. Use $j'=a_1 j$ as the new variable, so the shift is $W$ and the remaining multipliers are $u_i=a_i/a_1\bmod n$.

In the interval $nx-W<j'<nx$, the first coordinate changes by one, since the boundaries are fixed and separated. At least $\gg W/(\log n)^2$ integers there have both $j'$ and $j'+W$ prime to $n$. Indeed the count is
$$
 W\prod_{\ell\mid n}\left(1-\frac{2-[\ell\mid W]}{\ell}\right)+O(3^{\omega(n)})
$$
by inclusion-exclusion. At two the factor is $1/2$ when present. The product over the odd primes is bounded below by $\prod_{i=1}^{\omega(n)} i/(i+2)$, by listing them in increasing order. The error is $n^{o(1)}$.

## 3. No other coordinate can cover this strip

For another coordinate $u$ to change, $u j'$ modulo $n$ must lie within $W$ of $ny$ for some boundary $y$. Take the lattice of pairs $(r,s)$ with $s\equiv ur\bmod n$ and denote its shortest nonzero sup norm by $l$.

If $l\le B$, both coordinates of a shortest vector are nonzero. At a simultaneous hit,
$$
 \|s x-r y\|\le 2B W/n\le2 B^{-1-\kappa}.
$$
For large $n$ this forces the exact case $y\equiv\pm x,\ s=\pm r$. But then $(u\mp1)j'/n$ modulo one is nonzero, since $j'$ is a unit and $u\not\equiv\pm1$. It has denominator dividing $|r|$, because $r(u\mp1)\equiv0$. Its distance to an integer is at least $1/B$, impossible since it is at most $2W/n$.

If $l>B$, the number of hits for each $y$ is at most
$$
 1+6W/l+8W^2/n.
$$
Indeed the pairs of actual coordinates are lattice points in a box of side $2W$ after choosing integer lifts. Their determinants with a shortest vector are multiples of $n$ ranging over length at most $4Wl$. Each line contains at most $1+2W/l$ points. Multiply the bounds and use $l\le\sqrt n$ by pigeonholing $j-ui\bmod n$ for $0\le i,j\le\lfloor\sqrt n\rfloor$. This extends [the short-shift count](orbit-mask.md#2-short-shifts-and-separated-slopes) to a composite modulus.

Summing over the other coordinates and the fixed boundary list costs
$$
 O(k(1+W/B+W\eta))=o(W/(\log n)^2).
$$
Some permitted pair therefore changes just the first coordinate. This proves nonconstancy.

## 4. Arithmetic conclusion

At failure the [reciprocity argument](sparse-signatures.md#2-the-arithmetic-test) supplies a subgroup $J$ of order at least $\sqrt n/5$. For a unit with $d(n)$ negative positions $A$, some $h\in J$ has $hA\ne A$, since $|J|>d(n)$ under the proposed bound. The symmetric difference has at most $2d(n)$ positions. Its translates all give zero sum against $F$, contrary to §1 with $c=c_0/2$. For a pair of sequences use [the independence argument](sparse-signatures.md#3-why-the-two-exceptional-angles-are-independent).

The bound does not establish that such units exist for every conductor. The Diophantine input is the standard Baker–Wüstholz theorem, see A. Baker and G. Wüstholz, *Logarithmic Forms and Diophantine Geometry*, Cambridge University Press, 2007. No numerical value of the sequence-dependent threshold is asserted. Ian Doxsee used Astra 6.3 extensively. Independent review is pending.

The [sample checks](audit_first_jumps.py) include a numerical illustration for $(P,Q)=(1,3)$ at 211. The proof allows large shifts. Adjacent positions alone need not work.
