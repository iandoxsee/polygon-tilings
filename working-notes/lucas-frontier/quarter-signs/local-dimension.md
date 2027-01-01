# A lower bound on the number of independent square classes forced by one test prime

[Order calculation](BranchOrder.lean) · [Finite rank calculation](LocalDimension.lean) · [Applications](individual-collapse.md) · [Earlier class growth](../sieve/class-growth.md)

**Paper argument for independent review.** The earlier argument used a bound on the size of the coefficients to lift short square relations to identities. A single suitable finite prime can instead rule out *every* relation among a specified set of conjugates. This gives a quantitative obstruction for individual inputs, even if not all square classes of the field have been determined.

## 1. Statement

Let $n>30$ be squarefree, $K=\mathbb Q(\zeta_n)^+$, $\eta_i=\zeta_n^i+\zeta_n^{-i}$ and $r$ the binary dimension of the narrow class group modulo twice that group. Take admissible $P,Q$ as in [the application](individual-collapse.md), with $Q\not\equiv2\bmod4$. Write
$$
 B(X)=P^2-2Q-QX,\qquad B_i=B(\eta_i).
$$
Take $R=1$ for $4\mid Q$, $R(X)=\epsilon(2+X)$ for even $P$, and $R(X)=-1+\epsilon X$ for $PQ$ odd, with $\epsilon=\pm1$ congruent to $-Q\bmod4$ in the last two cases. Put $R_i=R(\eta_i)$.

Take a nonempty set $I$ of distinct positive units modulo $n$ represented below $n/2$. Require that, at primes of $K$ over divisors of $n$, the valuations of $B_i/R_i$ have the same parity for all $i\in I$. This condition concerns only index primes. In particular it holds when the $B_i,R_i$ are units there or when all the chosen automorphisms differ by elements of inertia at each exceptional index prime. It is automatic for $p,2p$ with $p$ prime since only the totally ramified prime $p$ can contribute there. For a single exceptional prime $q$ one can take indices congruent to one modulo $n/q$.

Set $S=\sum_{i\in I}i$. Suppose a prime $\ell\equiv\pm1\bmod n$ satisfies
$$
 \varphi(n)>2|I|+2^{\omega(n)}(4S+2)\sqrt{\ell}.                  \tag{1}
$$
Exclude $\ell\mid PQ\Delta$ when $PQ$ is even, and exclude $\ell\mid P^2-(2+\epsilon)Q$ when $PQ$ is odd. Then
$$
 \boxed{\qquad\text{failure at }n\quad\Longrightarrow\quad r\ge |I|-1.\qquad}
$$
One may use the ordinary class group if the ratios in §2 are totally positive. For example this holds with real roots and even $PQ$. The statement includes both split and nonsplit root-of-unity tori. No growth condition on the coefficients is needed. Without a good prime or an upper bound on the relevant rank, this need not give a contradiction.

For example take $n=p$ or $2p$ with $p$ prime and $\ell=O(p)$, in the stated nonexceptional residue cases. Taking the first $k$ odd positive integers with $k$ a sufficiently small constant times $p^{1/4}$ forces $r\ge k-1$. The constant can depend on the bound for $\ell/p$. This does not assert a supply of such prime pairs.

## 2. Global upper bound

Under failure the ratios $(B_i/R_i)/(B_j/R_j)$ have even finite valuations. At primes over $n$ this was assumed. Away from $2n$, any prime of $B_i$ determines the trace, has residue degree one and corresponds to an actual primitive divisor by the [order argument](../sieve/class-growth.md#1-from-failure-to-unramified-classes). Its valuation equals that in the norm and in $U_n$. A zero of $R_i$ would force the reduced root of unity to have order dividing 2 or 6, impossible there. At two the reduced root has order the odd part of $n$, greater than three, so $R_i$ is a unit. Also $B_i\equiv R_i\bmod4$.

Each such ratio therefore defines an extension unramified at all finite places by the square-modulo-four criterion. Class field theory bounds the dimension of their span in $K^\times/K^{\times2}$ by $r$. Since $F_i=B_iR_i$ differs from $B_i/R_i$ by a square, the span of the $F_i$ has dimension at most $r+1$. This step does not assume that a nontrivial unramified quadratic extension exists.

## 3. Local independence

Use $F(t)=B(t+t^{-1})R(t+t^{-1})$ modulo $\ell$. It has at least one simple nonzero zero over the algebraic closure. For even $PQ$, the two roots from $B$ are distinct and miss $t=-1$. For odd $PQ$ the two roots from $R$ are distinct and the exclusion prevents either from being a zero of $B$, even if $B$ is constant modulo $\ell$. The hypotheses imply $\ell>3$.

Fix a nonempty $J\subseteq I$. The function
$$
                    W(t)=\prod_{i\in J} F(t^i)
$$
remains geometrically nonsquare after every power substitution $t=u^b$ with $\ell\nmid b$. To see this, discard even multiplicities at nonzero roots and take a remaining root $\rho$ of largest order $h$. With $m=\max J$ pick an element $x$ of exact order $bmh$ satisfying $x^{bm}=\rho$. Indeed a primitive $bmh$-th root raised to $bm$ generates the $h$-th roots. Choose the exponent giving $\rho$ modulo $h$ and make it 1 modulo every prime of $bm$ outside $h$ by CRT. Separability holds since $m<\ell$ and $\ell\nmid bh$. The top factor gives an odd multiplicity at $x$. If a smaller factor contributes odd multiplicity, $x^{bi}$ has order at most $h$, implying $bmh\le bih$, impossible. [branchOrder](BranchOrder.lean) verifies the simple-zero step on the polynomial of remaining roots, given the chosen preimage. Even factors do not affect the conclusion.

Let $T$ be the split multiplicative group or the norm-one subgroup, of order $N=\ell-1$ or $\ell+1$ divisible by $n$. For every $a\mid n$, the elements of order dividing $a$ are the image of the $b=N/a$ power map on $T$. The character sum of $W$ over that image has absolute value at most
$$
                           (4S+2)\sqrt\ell.
$$
Here are details about the constants. Parametrize $T$ by $u$ on the split projective line with $0,\infty$ omitted, or by $u=(x+\nu)/(x-\nu)$ with $\nu^\ell=-\nu\ne0$ on the whole projective line over $\mathbb F_\ell$. In the latter case Frobenius conjugates $u$ to its inverse in the rational function field, so $W(u^b)$ descends to $\mathbb F_\ell$. The Laurent powers lie between $-2bS$ and $2bS$. Multiplying by the square of a denominator (in the nonsplit parametrization a power of $x^2-\nu^2$) gives a polynomial over the ground field of degree at most $4bS$ that is not a constant times a square. The quadratic polynomial character bound is at most $(4bS-1)\sqrt\ell$, including repeated roots. There is at most one extra summand from omitting zero or including infinity. Divide by $b$ for the fiber multiplicity.

Inclusion-exclusion over $a\mid n$ now bounds the sum on primitive $n$th roots by $2^{\omega(n)}(4S+2)\sqrt{\ell}$. At most $2|J|$ terms vanish, since each power permutes the primitive roots and $R$ has no zeros on them. If $\prod_{i\in J} F_i$ were a square, its root would be integral and reduction at every place above $\ell$ would give a square. The evaluations at primitive roots run through those embeddings, twice each. Thus every nonzero summand would be $+1$, contradicting (1).

This proves independence. [localDimension](LocalDimension.lean) proves the finite implication from the sum bound, zero count and square implication by injecting subsets into the binary group. Use the span in §2 for the group and the integer part of the sum bound for the cost. The class field and character estimates themselves are external to Lean.

## 4. Relation to the exact tests

For prime $n=p$, $r=0$ and $I=\{1,2\}$, (1) suffices to force each of the three tests in [§3 of the application](individual-collapse.md#3-a-single-prime-forces-a-divisor). Indeed one can apply the local sum argument directly to $F(t)=(x-t-t^{-1})$ or its product with $v-t-t^{-1}$ for $v=\pm1$. At any nonexceptional $x$ a consistent pattern would make the product at exponents 1 and 2 square at every primitive root. At $x=v$ in the second case consistency is immediate. At $x=\pm2$ in the first case it follows by taking a square root of $t$ in the odd-order subgroup and using the sum or difference with its inverse, whose square class is constant under Frobenius. The exact tests often work far beyond the sufficient bound (1).
