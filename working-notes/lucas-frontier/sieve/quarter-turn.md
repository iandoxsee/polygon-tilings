# A quarter turn of two intervals

**Proof draft for review.** For nonzero coprime integers $P,Q$ with $Q\equiv2\bmod4$ put $U_0=0$, $U_1=1$, $U_{n+2}=PU_{n+1}-QU_n$. A witness is a prime away from $P^2-4Q$ first dividing $U$ at the indicated positive index and occurring there to odd order.

Let $p<q$ be odd primes, $q>65536$. Write $h=(q-1)/2$ and $e$ for its odd part. Suppose
$$
 2^j\equiv-1\pmod e\quad\text{for some }j\ge0,\qquad
 p^2\not\equiv-1\pmod q .
$$
The first condition is automatic for $e=1$. Then for **every** $a,b\ge1$ there is a witness at each of
$$
 p^a q^b,\qquad 2p^a q^b .
$$
There is no test of the rank of a matrix of signs here. The condition on $e$ is substantial. For example it fails if $7\mid e$. We do not assert that this criterion subsumes the [rank criterion](mixed_rigidity.md).

For real roots use [Granville, Theorem 3](https://arxiv.org/abs/1212.6306), and for $a=b=1$ use the [squarefree draft](squarefree-complete.md). In the remaining cases a missing witness draws two intervals on a circle of $q$ points, one with step 1 and one with step $p$. We pair the signs with their own translates. When $h$ is even this only forces symmetry under a quarter turn, multiplication by a square root of $-1$. The main point is how rigid that symmetry is, even for intervals with unrelated lengths.

![How the four interval steps split into lines.](quarter-turn.svg)

## 1. A pairing at conductor q

Assume $P^2<4Q$, $a+b\ge3$, $N=p^a q^b$ and failure at $N$ or $2N$. Write $K_d=\mathbb Q(\xi_d)$, $\xi_d=\zeta_d+\zeta_d^{-1}$ for a primitive $d$th root. Take
$$
 B=\operatorname{Norm}_{K_N/K_q}(P^2-2Q\mp Q\xi_N)
$$
with minus at $N$, plus at $2N$. Write $G=(\mathbb Z/q)^\times/\{\pm1\}$ and $F$ for the binary sign vector of $B$ (negative gives 1). Use the [two-interval calculation, §1](mixed_rigidity.md#1-a-mask-with-two-intervals). For $f_d$ the indicator of $\{\pm1,\ldots,\pm d\}$ and the lengths $D,L\in[0,h]$ defined there,
$$
 F(x)=f_D(x)+f_L(p^{-1}x),\qquad Y=F+E\mathbf1\in C_q^\perp .
$$
Here $C_q$ contains the sign patterns of the units $E_r$ in [the lower test](windows.md) and all their translates. The bit $E$ is the valuation of $B$ modulo two at the unique place over $q$. All other odd places have even valuation by the [order and unique-place argument](compression.md#arithmetic-inputs). Also $B\equiv1\bmod4$ since the trace of $\xi_N$ vanishes already on removing one repeated prime.

Pair $B$ with $\sigma_r B$ by quadratic Hilbert reciprocity for each $r\in G$, as in the [self-pairing method](self-pairing.md). At two the symbols are trivial by the unramified unit argument in [the comparison proof](comparison.md#2-choose-a-reference-to-handle-two). At $q$ the uniformizer $\pi=2-\xi_q$ satisfies $\sigma_r\pi/\pi\equiv r^2$ in the residue field, by factoring both terms into opposite cyclotomic differences. The residue action is trivial. Thus $\sigma_r B/B$ is a square locally by Hensel's lemma. The local symbol equals $(B,B)=(B,-1)$ with bit $Eh\bmod2$. All remaining finite symbols are trivial. Hence
$$
 \sum_{x\in G} F(x)F(rx)=Eh,\qquad \sum_{x\in G}Y(x)Y(rx)=0\pmod2 .
$$

Choose a generator and write $Y$ as a polynomial in the cyclic coordinate $T$. Then $Y(T)Y(T^{-1})=0$ modulo $T^h-1$. Each $e$th root over $\overline{\mathbb F}_2$ is conjugate by Frobenius to its inverse, so its multiplicity in $Y$ is at least $\lceil h/(2e)\rceil$. If $h$ is odd this gives $Y=0$. If $h$ is even, $T^{h/2}-1$ divides $Y$, so multiplication by $T^{h/2}$ fixes it. In other words $F(ix)=F(x)$ for $i^2=-1\bmod q$.

## 2. Lift only the coincidences

In the even case we claim that the symmetry forces at least one of
$$
 f_D(x)+f_L(r^{-1}x),\qquad r=p,\ ip
 \tag{1}
$$
to be constant off zero. Work over $\overline{\mathbb F}_2$. Compare $F(x)$ and $F(i^{-1}x)$, extending by zero at the origin. Sum against $X^{2x}$ at every nonidentity $q$th root $X$. Adding the center to all four intervals costs zero. Geometric summation gives
$$
 R(U,A)+R(iU,iA)+R(V,B')+R(iV,iB')=0,\qquad
 R(u,v)=\frac{X^u+X^{-u}}{X^v+X^{-v}},
$$
where $A=1$, $B'=p$, $U=2D+1$, $V=p(2L+1)$ modulo $q$. Clear the four denominators. The resulting sum vanishes also at 1. Thus each exponent modulo $q$ occurs an even number of times, since $X^q-1$ has distinct roots.

We want to separate directions in the exponents, which is impossible directly in a finite cyclic group. Instead make $A,B',U,V$ formal basis vectors over the Gaussian integers, using the formal imaginary unit for $i$. Evaluate back modulo $q$ by sending these symbols to the listed values. For every pair of monomials with equal evaluated exponents take the difference of their formal exponents as a row. Each exponent is a sum of one signed numerator step and three signed denominator steps. It has Euclidean length 2 since real and imaginary steps in a common coordinate are orthogonal. Each row therefore has length at most 4.

Quotient $\mathbb Q(i)^4$ by the row span. Every Gaussian integral vector killed in the quotient evaluates to zero modulo $q$. Indeed a nonzero pivot minor of size $d$ on independent rows has squared absolute value at most $4^{2d}\le65536$ by Hadamard's inequality. It stays nonzero on reduction. Cramer's rule expresses the vector using only this denominator, proving the assertion (the zero-rank case is immediate).

The image lattice $\Lambda$ of the Gaussian integral vectors is free abelian of finite rank. The evaluation map factors through it. The four denominator steps are nonzero and distinct up to sign there since they are so modulo $q$. All prescribed cancellations persist. Thus the rational identity holds in the fraction field of the Laurent ring $\overline{\mathbb F}_2[\Lambda]$, with $X^v$ denoting a monomial. Only the exponents have been lifted. The coefficients still have characteristic two.

## 3. Separate the lines

Group the fractions by the **rational** line of the denominator step. A nonzero step and its multiple by $i$ are linearly independent over $\mathbb Q$, so a group has at most two members. On a given line take a primitive lattice generator $W$, extend it to a basis, and put $z=X^W$. A denominator on that line has the form $z^k+z^{-k}$ for $k>0$. Its only prime factors up to units are $z-\omega$ for roots of unity $\omega$. A denominator on a different line cannot vanish identically at $z=\omega$, since its two terms have distinct powers in another coordinate. The Laurent ring is factorial. Since the total is zero, each line's sum must therefore itself be Laurent polynomial.

We need to show that this polynomial is supported on the line. An off-line numerator step contributes to two distinct nonzero cosets modulo $\mathbb Z W$, with a single Laurent monomial as coefficient in each before division. Such a coefficient divided by a denominator cannot be Laurent polynomial. The only possible rescue is a second fraction contributing to the same coset. But the two denominator lengths are distinct. Choose a primitive root $\omega$ of order the odd part of the larger length $k$. The pole at $\omega$ has order $2^{1+v_2(k)}$. A smaller length divisible by that odd part has strictly lower 2-adic valuation, and any other smaller length has no pole there. The monomials do not vanish there. Thus the poles cannot cancel in this coset.

Consequently every group is supported on its own line. Distinct lines meet only at zero, so each group is constant. Specialize back to nonidentity $q$th roots using the evaluation map, where no denominator vanishes. The group containing $A$ either includes $B'$, includes $iB'$, or is a singleton (then all are singletons). In each case a pair of terms corresponding to one choice in (1) has constant sum. Subtracting this constant from its Fourier polynomial leaves a multiple of $1+X+\cdots+X^{q-1}$, after reduction of exponents modulo $q$. Thus its coefficients off zero are constant, proving (1).

## 4. The two exceptional points

If (1) holds with $r=p$ then $F$ is constant. Suppose it holds with $r=ip$. We have $r\ne\pm1$. Equality of the two sets implies $D=L$, and for $0<D<h$ summing squares gives $r^2=1$ because $D(D+1)(2D+1)/3$ is nonzero modulo $q$. Thus equality gives only constant intervals.

For complementary sets $D+L=h$ and
$$
 r\{\pm1,\ldots,\pm L\}=[D+1,q-D-1].
$$
Discard constant intervals. If $L=1$, then $r=\pm h$. If $2\le L<h$, shifting the left side by $r$ loses two elements. The right side loses $\min(|r|_q,2L,q-2L)$ where $|r|_q$ is the least absolute residue in magnitude. Thus $r=\pm2$. The right side then contains 2, forcing $D=1$ and $L=h-1$.

In both cases replacing $ip$ by $p$ rotates a singleton or the complement of a singleton on $G$. So $Y$ is a constant plus the indicator of two distinct classes $t,it$. Orthogonality against translates of $E_3$ would make $J(x)+J(ix)$ constant for $J(x)=[q/3<(x\bmod q)<2q/3]$. This cannot be 1 since the weight of $J$ is less than $h/2$. It cannot be zero either, since the complement is $f_{\lfloor q/3\rfloor}$, whose nonzero sum of squares rules out invariance under $i$.

Hence $Y$ is constant, necessarily zero since the sign of an odd lift of a primitive root has odd weight by Eisenstein's lemma. This is exactly the input of [§§3–5 of the two-prime argument](mixed_rigidity.md#3-only-three-cutoffs-remain). There the return restriction excludes $E=1$, the cutoff reduces to an end or midpoint modulo $pq$, and testing a repeated prime contradicts each remaining case.

The proof depends on the cited drafts. The [small check](audit_quarter_turn.py) illustrates the interval step and is not needed to deduce the result. There is no end-to-end Lean verification or claim of priority. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and checks.
