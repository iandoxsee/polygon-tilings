# One prime in the primitive part

[Signed layer and projective comparison](signed-lift.md) · [Real approximation](lift29.md) · [Angular argument](geometry30.md)

Fix $n>30$ and a rational prime $p$. Let $T$ denote the primitive part with all multiplicities. Write
$$
 d=\varphi(n)/2\ge6,\qquad B=\max(P^2/4,|Q|).
$$
Count admissible pairs up to the sign of $P$, equivalently by their normalized ratios $P^2/Q$. The equality of these two counts uses coprimality and the fact that $P^2$ is positive. The following are paper arguments.

**Results for $T=p^a$, $a\ge1$.** For any real $X\ge1$, the number of normalized pairs in the interval
$$
 X\le B< X^{d/2-1}/2^{n+1}
$$
is at most $2d$, independent of $p$, $X$ and the exponent. There is also an all-heights bound
$$
 d(d+1)\,2^{8(d+2)}
$$
using a classical unit equation theorem. Both statements include the case $a=2e$ of interest and also successful pairs with $a$ odd. These results constrain a fixed primitive prime as the coefficients and exponent vary. They do not bound how many different primes can occur, or prove that even exponents are impossible.

These arguments avoid ABC. For multiplicity at least two the existing [effective coefficient box](FiniteSimple28.lean) already gives a stronger qualitative conclusion at sufficiently large height. Here the point is an independent count with explicit dependence on the degree or the height.

## An elementary gap with two alternatives

Let $s=2+\zeta_n+\zeta_n^{-1}$, $K=\mathbb Q(s)$, and $s_i$ the $d$ conjugates. The signed factor is
$$
 F_n(P,Q)=N_{K/\mathbb Q}(P^2-sQ)=\prod_{i=1}^d(P^2-s_i Q).
$$
A primitive $p$ misses $Q$ and $P$. Thus $P^2/Q$ modulo $p$ is a root of the monic minimal polynomial of $s$ reduced modulo $p$, giving at most $d$ possible residues. For two pairs $(P_1,Q_1),(P_2,Q_2)$ of heights $B_1\le B_2$ let $D=P_1^2Q_2-P_2^2Q_1$. If the ratios are distinct then
$$
 1\le|D|\le8B_1B_2.
$$

**Large primitive part.** Group the points with $T_i\ge B_i^{d/2}$ by their residue at $p$. In a common class,
$$
 p^{\min(a_1,a_2)}\mid D
$$
by [deep_lift](Rigidity29.lean), since both primitive parts consist solely of powers of $p$. For distinct exponents this is the exact valuation by [Projective30](Projective30.lean), since the signed corrections and first coefficients are units at $p$. Consequently $B_2\ge B_1^{d/2-1}/8$. This also works when other primitive primes occur, provided the power of this one prime already reaches $B_i^{d/2}$.

**Small primitive part.** Group the points with $T_i<B_i^{d/2}$ by the real conjugate $s_j$ chosen in [close_exists](Rigidity29.lean). The estimate $|P_i^2-s_jQ_i|\,B_i^{d-1}\le2^n T_i$ gives, in a common class,
$$
 1\le |D|\le2^n(B_1^{1-d/2}B_2+B_2^{1-d/2}B_1)
 \le 2^{n+1} B_1^{1-d/2} B_2.
$$
This step does not require common prime support. The two groups together prove the interval bound.

### A higher exponent

Fix $0<\varepsilon<1$. For $B>1$ split the range $1\le T<B^d$ into at most $\lceil d/\varepsilon\rceil$ bands $B^u\le T<B^v$ with $0\le u<v\le d$ and $v-u\le\varepsilon$. In one band fix both the real conjugate and the residue at $p$. The same two estimates give
$$
 B_1^u \le |D|\le 2^{n+1}B_1^{v-d+1}B_2.
$$
Here $v-d+1\le1$ is enough to dominate the second summand even when its exponent is positive. For $T\ge B^d$ the large-part argument alone gives $B_2\ge B_1^{d-1}/8$. Thus there are at most $d^2\lceil d/\varepsilon\rceil+d$ normalized pairs in $X\le B<X^{d-1-\varepsilon}/2^{n+1}$. At $X=1$ the interval is empty. In contrast with a comparison at fixed $T$, these gaps allow arbitrary changes of the exponent.

## Letting the prime vary at high multiplicity

Fix $\kappa>0$. Uniformly for **every** $n>30$ and sufficiently large $X$ depending only on $\kappa$, there are at most
$$
 4(16X)^{1/\kappa}+2
$$
normalized pairs in $X\le B<2X$ for which $T=p^a$ for **any** prime $p$ and $a\ge\kappa d$. Thus for $\kappa>2/3$ these pairs have density zero in the height range, uniformly in the index. The total number of admissible normalized pairs in the range has order $X^{3/2}$ by ordinary coprime lattice counting. For a lower bound take $1\le P\le\sqrt X$, $X\le Q<2X$, discard the finitely many degenerate possibilities and use Möbius inversion. The main term is $X^{3/2}/\zeta(2)$ with error $O(X\log X)$.

Indeed $|P^2-s_i Q|\le 8B<16X$, whence $p\le Y=(16X)^{1/\kappa}$. The rank condition gives $p\equiv\pm1\pmod n$. There are at most $2(Y/n+1)$ such primes, and if any exists then $n\le Y+1$. Multiplying by $2d\le n$ gives the claim once the elementary gap covers this entire height range.

For that coverage we need $(d/2-2)\log_2 X>n+2$. If $s=\omega(n)$, the $i$th prime divisor in increasing order is at least $2i-1$ for $i\ge2$. Hence
$$
 n/\varphi(n)\le2\prod_{i=2}^s\frac{2i-1}{2i-2}\le 2\sqrt{2s-1}\le 2\sqrt{2\log_2 n}
$$
by squaring and telescoping. Since $d/2-2\ge d/6$ and $n\le Y+1$, the required inequality follows uniformly as $X$ grows. This bound on high exponents does not control the first possible even exponent $a=2$ for large degree.

There is a simultaneous version for **all indices at once**. For each $p\le Y$ the possible $n$ divide $p-1$ or $p+1$. Summing the per-prime bound $2d=\varphi(n)$ over those divisors costs at most $2p$ by the totient sum identity. Thus at most $2Y\pi(Y)$ normalized pairs in the height range have such a high pure power at even one index $n>30$. For $\kappa\ge4/3$ this is $o(X^{3/2})$, including equality since $\pi(Y)=o(Y)$. In particular, for density one of pairs no index above 30 has a pure prime power of exponent at least $2\varphi(n)/3$ as its primitive part. The same density statement for $B\le X$ follows by dyadic summation.

## Uniform count across all heights and exponents

A theorem of F. Beukers and H. P. Schlickewei, *The equation $x+y=1$ in finitely generated groups*, Acta Arith. **78** (1996), 189–199, bounds the number of solutions to $x+y=1$ in a multiplicative subgroup of $(\mathbb C^\times)^2$ of finite rank $r$ by $2^{8(r+1)}$. The important point here is to keep the rank independent of $p$ and $a$.

Write $b=P^2-sQ$. There is just one prime ideal of $K$ over $p$ dividing $b$. Indeed $Q$ is invertible modulo $p$, $s$ must reduce to $P^2/Q$, and $\mathcal O_K=\mathbb Z[s]$. The residue degree is one. The same argument works for an index prime in the norm, since such a prime cannot divide $Q$. The signed layer theorem makes this latter prime unique if present, determined by $n$ alone among the possible candidates, and its exponent is one. Hence
$$
 (b)=\mathfrak p^a\,\mathfrak c
$$
where $\mathfrak p$ has at most $d$ choices and $\mathfrak c$ at most $d+1$ choices including the unit ideal.

Fix these two ideals, assuming the class is nonempty, and choose a base element $b_0$ from a solution. All ratios $b/b_0$ are units outside $\mathfrak p$. Their group has rank at most $d$ by Dirichlet's unit theorem and the single additional valuation. **No principality of $\mathfrak p$ is required.**

Choose any three distinct embeddings, using $b_i=P^2-s_iQ$. Then
$$
 \frac{(s_2-s_3)b_1}{(s_2-s_1)b_3}
 +\frac{(s_3-s_1)b_2}{(s_2-s_1)b_3}=1 .
$$
The ratios $(b_1/b_3,b_2/b_3)$ are a translate of a subset of the image of the unit group just described under the multiplicative map $w\mapsto(w_1/w_3,w_2/w_3)$. Including both fixed factors and the base point takes **one** extra generator in the product group. Its rank is therefore at most $d+1$. The first coordinate is a nonconstant fractional linear function of $P^2/Q$ and is injective. Applying the stated theorem and multiplying by the number of ideal choices proves the bound.

The same reasoning for a fixed support of $k$ primitive primes, with all exponents free, gives at most $d^k(d+1)2^{8(d+k+1)}$ normalized pairs. This uses $d-1+k$ for the rank before the translate. The bound gives neither the list of pairs nor their maximum height.

## Independent audit of the preceding arguments

* **Signed factor.** The digit condition requires $m^2\mid T$ for the changed pair. The unit condition on the following digit forces exact multiplicities only on the marked support. It does not exclude a remaining factor. The signed inherited term can be replaced by the seed's signed value because every proper layer is a unit and agrees modulo $m$. I independently recomputed the displayed Mersenne example by the lcm formula. It gives correction 1, normalized residue 558, and Euler criterion 1092 modulo 1093. The prime is 1 modulo 4, so changing the sign cannot save that square. The pattern counts over unrestricted lifts in [signed-lift](signed-lift.md) do not transfer to bounded rational representatives.
* **Variable first coefficients.** The scaled pairs need not be coprime. The raw rank argument in [Projective30](Projective30.lean) only uses the indicated units and rank law. The power of the scaling factor on the signed layer is $\varphi(n)$, since the binary norm has degree $d$ in $P^2,Q$. Keeping the sign is essential for equality to every precision. The four-value count is conditional on one fixed first coefficient, target $T$, index and primitive residue.
* **Dyadic sign at correction two.** The possible nontrivial place has $v(B)=v(B_0)=1$ and $v(B/B_0-1)\ge2e-1$. For the order-one reduction, $4\mid(r-1)/2$ cancels the linear coefficient of the symmetric Laurent sum in characteristic two. At order three the relevant rows force $3\mid h$, so the derivative at the reduced primitive cube root vanishes. With $v(U-1)\ge2$ the coefficient $DE/4$ in [geometry30](geometry30.md) has positive valuation. Hensel gives the displayed norm equation, and $Ez/2$ need not be integral for that identity in the local field.
* **Return character.** In the nonsplit parametrization $J(\pm u)\ne0$ and its discriminant is $16u^2\lambda/(1-\lambda)^2$. The quadratic norm character on $J(-X)$ is nonprincipal by surjectivity, even if the other character is trivial. Thus the stated degree-four character estimate follows from the quoted function-field bound. In the sieve, $N/d<M/(4bd)$ and the subgroup order is an integer at least $2M/(bd)$, so rounding up the class length is harmless. The character sum divided by the available count is at most $n^{-3\rho/2+o(1)}$ for fixed $\rho>0$. For short periods, if $\ell\mid b$ the least representative already avoids $\ell$. Otherwise adding $bM$ when needed changes the residue modulo $\ell$.
* **Missing dyadic row.** The reference has $1+2s=(1+2\zeta)(1+2\zeta^{-1})$ and is positive. Reduction at three must use the geometric sum before division, as stated. For odd $m$, the Ramanujan sum has odd parity precisely when the common divisor is $m/\operatorname{rad}(m)$, since the totient quotient is odd only if all odd primes of $m$ survive and the Möbius factor requires a squarefree quotient. This checks the parity reduction for $4\nmid n$. No constant-sign conclusion follows in this row.

I found no counterexample to the stated reductions. The reciprocity and character estimates remain paper arguments, as do the new gap and unit-equation bounds above.
