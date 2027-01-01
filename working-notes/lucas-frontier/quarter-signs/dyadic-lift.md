# A single-index obstruction by comparing a square root with its Frobenius translate

[Lean digit lemmas](DyadicLift.lean) · [Checks](audit-dyadic-lift.py) · [Class bound](local-dimension.md) · [Earlier coefficient window](effective-granville.md)

**Paper proof for review.** No search for small auxiliary primes is needed here. For a putative integral square root $y$ in the real cyclotomic field, the product $y\sigma_2(y)$ has a prescribed sign modulo four at **all** places over two. This removes a sign choice at each place. We recover a short polynomial from enough binary digits of this product, then contradict a simple zero. Coefficient sizes enter logarithmically.

## 1. Consequences

Take admissible Lucas coefficients $P,Q$ with $Q\not\equiv2\bmod4$. A witness is a prime outside the discriminant appearing first at the given index with odd multiplicity. Let $p\ge17$ be prime, $K=\mathbb Q(\zeta_p)^+$ and $r$ the binary rank of the narrow class group modulo twice itself. Put
$$
 t=r+2,\qquad S=t(t+1)/2,\qquad H=4(P^2+4|Q|),\qquad
 L=4096t^2.
$$
For $4\mid Q$ put $M=\lceil4\log_2(2H^t)\rceil$. In the other cases put $M=\max(L^2/32,\lceil4\log_2(2H^t)\rceil)$.

**Each of $p,2p$ has a witness** under the corresponding condition
$$
 \begin{array}{c|c}
 4\mid Q & p-1>48MS\\
 Q\text{ odd} & p-1>300MSL .
 \end{array}                                                       \tag{1}
$$
There is no restriction on the number of places above 2 or the correction at $p$. As in [the dimension test](local-dimension.md), it suffices to bound the rank of the actual ratios, even if the full narrow rank is larger. For example if $r$ stays bounded, (1) allows coefficient heights $H$ growing exponentially in $p$ with a sufficiently small constant in the exponent.

The [earlier class growth proof](../sieve/class-growth.md) lifted short **vanishing sums** using bounds polynomial in the house and dependent on the conductor. Here we lift a **congruence** by locating the support of the coefficients modulo a large power of two. The proof below gives an extension to other odd squarefree conductors subject to the index-prime parity condition.

## 2. From failure to one integral square

Use conductor $f=p$ and $s=1,-1$ for $p,2p$ respectively. More generally take any odd squarefree $f>30$, the same two indices $f,2f$, and distinct positive unit representatives $i$ below $f/2$ with cardinality $t$, replacing $S$ by their sum. Use the [equal valuation parities](local-dimension.md#1-statement) for the ratios below at primes above $f$. For $p$ these are automatic by total ramification. For composite $f$, use $\varphi(f)$ in place of $p-1$ in (1), use the rank bound at conductor $f$, and replace the 2 inside $\log_2(2H^t)$ by $D=(f+1)^{2\cdot2^{\omega(f)}+3}$. For prime $f$ put $D=2$. In that case the representatives $1,\ldots,t$ qualify under (1).

Write $\zeta=\zeta_f$ and use integral Laurent polynomials
$$
 c_i=2+s(Z^i+Z^{-i}),\qquad B_i=P^2-Qc_i,
$$
$$
 R_i=\begin{cases}
 1&4\mid Q,\\
 \epsilon c_i &2\mid P,\\
 -1+\epsilon s(Z^i+Z^{-i})&PQ\text{ odd},
 \end{cases}
 \qquad F_i=B_iR_i,
$$
where $\epsilon=\pm1$ agrees with $-Q\bmod4$ when used. Then $B_i\equiv R_i\bmod4$ coefficientwise. The values of $R_i$ at $\zeta$ are units above two since its reduction has order $f>6$. The same holds after doubling the index. By [the unramified ratio argument](uniform-overlap.md#2-reduction-and-composite-extension), at failure the classes of $F_i(\zeta)$ span a space of dimension at most $r+1$. Therefore for some nonempty subset $I$,
$$
 y^2=\prod_{i\in I}F_i(\zeta),\qquad y\in\mathcal O_K .
$$
Integrality follows from the monic equation. With $\sigma:\zeta\mapsto\zeta^2$ put
$$
 Y=y\sigma(y),\qquad W(Z)=\prod_{i\in I}F_i(Z)F_i(Z^2).
$$
Then $Y^2=W(\zeta)$ and all conjugates of $Y$ have absolute value at most $H^t$ since each $F_i$ has house at most $H$. The radius of $W$ as a Laurent polynomial is at most $6S$.

## 3. The forced branch

Set
$$
 G=\prod_{i\in I}R_i,\qquad A=\frac{\prod_{i\in I} B_i-G}{4G},
 \qquad A'=A(Z^2),\qquad E=G(Z)G(Z^2).
$$
Use Laurent rational functions integral at the dyadic places after evaluation. With $a=A(\zeta)$, write $y/G(\zeta)=1+2v$ in the product of dyadic integer rings. This is possible since the square is $1+4a$ and reduction modulo two is a product of fields. Then $v+v^2=a$, and $\sigma(v)\equiv v^2\bmod2$ because two is unramified with Frobenius $\sigma$. Consequently
$$
                Y/E(\zeta)\equiv1+2a\bmod4.                      \tag{2}
$$
[forcedBranch](DyadicLift.lean) verifies the identity in each component. No synchronization across places is assumed.

Coefficientwise over the Laurent localization,
$$
 (1+4A)(1+4A')=(1+2A)^2+8U,\qquad
 U=(A'-A^2+4AA')/2 .
$$
Indeed $A'\equiv A^2\bmod2$ by Frobenius on rational functions. In particular $E A$ and $E^2 U$ are integral Laurent polynomials of respective radii at most $3S$ and $6S$, by clearing denominators before dividing the second numerator by two.

At $\zeta$ the series
$$
 \mathcal B=\sum_{j\ge0}\binom{1/2}{j}8^j U^j(1+2A)^{1-2j}
$$
evaluates to a root of $(1+4a)(1+4\sigma a)$ congruent to $1+2a\bmod4$. Indeed the coefficients for $j>0$ have valuation at least $j+1$ by the Catalan formula. The binomial series converges, and its square is the asserted product. In each dyadic field opposite roots of this unit differ by an element of valuation one, so (2) gives **exact equality** $\mathcal B(\zeta)=Y/E(\zeta)$. See also [sameBranch](DyadicLift.lean) for the congruence version.

Truncate at $0\le j<M$ and expand $(1+2A)^{1-2j}$ binomially through powers $0\le k<M$ of $2A$. The coefficients multiplying $U^j A^k$ are integers, with valuation at least $j+k$. The discarded terms vanish modulo $2^M$. Since $2j+k\le3M$, the truncated expression is $N/E^{3M}$ with $N$ integral Laurent of radius at most $9MS$. Thus
$$
                  Y\equiv E(\zeta)\, N(\zeta)/E(\zeta)^{3M}
                           \pmod{2^M}.                              \tag{3}
$$
The key issue is to clear this denominator without losing $M$ bits of archimedean precision.

## 4. A denominator with small house

For $4\mid Q$ take $C=1$. Otherwise put
$$
 C_L(T)=\prod_{j=1}^{L-1}(1-T^j)^{L-j},\qquad
 h=\left\lceil\frac{12M}{L(L-1)/2}\right\rceil,\qquad
 C(Z)=\prod_{i\in I} C_L(Z^{12i})^h .
$$
For $|T|=1$ we have $\log |C_L(T)|\le L\log L$, with zeros interpreted separately. Indeed put $\rho=1-1/L$. The inequality $|1-v|\le\rho^{-1/2}|1-\rho v|$ for $|v|=1$, followed by the convergent log series, gives
$$
 \log |C_L(T)|\le
 -\frac{L(L-1)}4\log\rho
 -\sum_{k\ge1}\frac{\rho^k}k
   \sum_{j=1}^{L-1}(L-j)\operatorname{Re}(T^{kj})
 \le L/4+(L/2)\log L .
$$
The inner sum is at least $-L/2$ by expanding $|1+T^k+\cdots+T^{(L-1)k}|^2$. This is the Fejér kernel bound.

Since $M\ge L^2/32$, $h\le57M/L^2$. Therefore
$$
 \deg C\le 2S h(L^3-L)\le114SML,\qquad
 \log_2\max_{|Z|=1}|C(Z)|\le 57tM\log_2(L)/L<M/4.
$$
The last inequality uses $L=4096t^2$ and $\log_2 L\le12t$.

Each $Z^{3i} R_i(Z)R_i(Z^2)$ has leading and constant coefficients of absolute value one, and its roots are $12i$-th roots of unity of multiplicity at most four. This follows by putting $v=Z^i$ and using $v^2\pm 2v+1$ or $v^2\pm v+1$ and their substitutions at $v^2$. Thus this polynomial divides $(1-Z^{12i})^4$ in the integer polynomial ring. It follows that $C$ is divisible by $(Z^{3\sum_{i\in I}i}E)^{3M}$, since each $C_L(Z^{12i})^h$ contains $(1-Z^{12i})^{12M}$.

## 5. An exact polynomial square is impossible

Set $J=9MS+3S$. Multiplying (3) by $\zeta^J C(\zeta)$ gives
$$
             \zeta^J C(\zeta)Y\equiv V(\zeta)\pmod{2^M}
$$
for an integer polynomial $V$ of degree at most $\deg C+2J$. Indeed the Laurent quotient $C/E^{3M}$ has exponents between zero and $\deg C$ by the preceding divisibility, also trivially when $E=1$. Multiplication by $EN$ increases the radius by at most $J$. All values after clearing are algebraic integers, and the congruence holds in every completion at two, hence modulo $2^M$ in $\mathbb Z[\zeta]$.

An algebraic integer in $\mathbb Q(\zeta)$ of house at most $W_0$ has coefficients of absolute value at most $D W_0$ in the integral basis $1,\zeta,\ldots,\zeta^{\varphi(f)-1}$. For prime $f$, extend the coefficient vector by a final zero. Fourier inversion subtracting this zero coefficient cancels the unknown Fourier value at the identity and gives the bound $2W_0$. For composite $f$, both $\Phi_f$ and $(Z^f-1)/\Phi_f$ have coefficients bounded by $(f+1)^{2^{\omega(f)}}$ by the Möbius product expanded through degree $f$. Lagrange interpolation at the primitive roots $\xi$ gives the stated $D$ since synthetic division by $Z-\xi$ costs at most a factor $f$ and $1/\Phi_f'(\xi)$ equals the value of the complementary polynomial divided by $f\xi^{f-1}$.

Let $T$ be the polynomial in this basis for $\zeta^J C(\zeta)Y$. Each coefficient has absolute value at most $D\,2^{M/4}H^t\le 2^{M/2}$. Under (1),
$$
               2\deg C+4J<\varphi(f).
$$
Indeed $4J\le48MS$, and for odd $Q$ the total is at most $276MSL$. Hence beyond degree $\deg C+2J$ each coefficient of $T$ is a multiple of $2^M$ by the congruence and uniqueness in the integral basis. It is zero by size. This is the elementary step [coeffZero](DyadicLift.lean).

We have proved the identity
$$
                         T(Z)^2=Z^{2J} C(Z)^2 W(Z)
$$
as polynomials. The values agree at $\zeta$ and both degrees are below $\varphi(f)$ by the preceding inequality and the radius bound on $W$. But the root ratio $\gamma$ of the Lucas polynomial is nontorsion by admissibility. For $m=\max I$ take any complex root of $Z^{2m}=s\gamma$. This is a simple zero of $B_m(Z^2)$ since the two target values $s\gamma,s\gamma^{-1}$ are distinct. It is not a zero of any other factor from $B$ since all other exponents are smaller, which would force torsion by raising to powers. The factors $R$ have only torsion zeros. Hence the right side has odd multiplicity there, a contradiction.

## 6. Consequence inside the effective window

Write $B=b^{10000}$ as in [the effective theorem](effective-granville.md). For **every** prime $p$ with $\log p\ge600B$, failure for either $p$ or $2p$ at any admissible coefficients with $Q\not\equiv2\bmod4$ implies $r>p^{1/20}$. Here $r$ may again be replaced by any valid upper bound on the dimension of the relevant ratios. No distribution of ranks is asserted.

Indeed in that range the earlier [exception window](ExceptionWindow.lean) gives $|P|\le2e^V,\ |Q|\le e^{2V}$ at failure, with $V\le\exp(1000B)p^{-0.999999}\le p^{0.667}$. If $r\le p^{1/20}$, then $t\le2p^{0.05}$, $S\le4p^{0.10}$, $L\le 2^{14}p^{0.10}$ and $M\le 2^{24}p^{0.717}$ by $\log H\le\log32+2V$. Thus $300MSL\le2^{49}p^{0.917}<p-1$. This contradicts (1). The height cap here uses the pinned constants. The individual test (1) is independent of that choice.

The proof does not settle arbitrary ranks. It also needs the dyadic coefficient congruence and does not address $Q\equiv2\bmod4$ at the base index. For repeated indices the ordinary shared-support transfer still applies, with height measured on the sampled coefficients.

## 7. Sharper tests for growing rank

The following refinements use the same proof. One can substitute the [explicit rank bound](minus-rank.md) for $r$ throughout.

**When $4\mid Q$.** Put $H_0=P^2+4|Q|$ and $m=\lfloor\log_2(2H_0^t)\rfloor$. A sufficient condition at $p$ and $2p$ is just
$$
                         p-1>12tm.                                  \tag{4}
$$
Indeed $R_i=1$. Use the series in §3 separately for $A_i=(B_i-1)/4$ and multiply the resulting roots. The product has the right square and reduces modulo four to $1+2\sum_i A_i\equiv1+2A$, so it is still $Y$ at every dyadic place. It does not require the individual $B_i$ to be squares. In the term indexed by $j,k$ for factor $i$, the valuation is at least $j+k$ and the radius at most $(3j+k)i$ because $U_i$ has radius at most $3i$. Keep only terms with total $\sum(j+k)\le m$. They have radius at most $J=3tm$. The others vanish modulo $2^{m+1}$.

Now $Y$ has house at most $H_0^t$. The coefficients of $\zeta^J Y$ in the integral basis are bounded by $2H_0^t<2^{m+1}$. The congruence forces their support into degrees $0$ through $2J$ exactly as in §5. The radius of $W$ is at most $3S\le 2J$ since $m\ge t$. Thus the two sides of the square identity have degree at most $4J$ and (4) suffices.

**When $Q$ is odd.** Replace $L$ in §1 and in the definition of $M$ by $4096t\lceil\log_2(2t)\rceil$. All degree bounds persist. In the house estimate use $\log_2 L\le14\lceil\log_2(2t)\rceil$ and $57\cdot14<4096/4$. These estimates are for prime conductor.

**Uniform consequence.** In §6 the necessary rank at failure can thus be increased to
$$
   r>p^{0.166}\quad (4\mid Q),\qquad
   r>p^{0.08}\quad (Q\text{ odd}).
$$
For the first claim $t\le 2p^{0.166}$ would imply $m\le 16t p^{0.667}$ and $12tm\le768p^{0.999}<p-1$. For the second, $t\le2p^{0.08}$ implies $S\le4p^{0.16}$ and $L\le p^{0.081}$ since $8192\log_2 p\le p^{0.001}$ in this range. Hence $M\le 256p^{0.747}$ and $300MSL\le307200p^{0.988}<p-1$. Both contradictions use only the coefficient window and an upper bound on the required rank. In particular the improvement compares powers of the index throughout a range, independently of any finite census.

[DyadicWindow.lean](DyadicWindow.lean) formally derives $4\log_2(2H^t)\le4+t(20+12V)$ at a failure from the earlier coefficient theorem. Its witness implication assumes the arithmetic digit obstruction. The estimates in §§6–7 for specific exponents are on paper.

## Verification

[DyadicLift.lean](DyadicLift.lean) proves the forced branch, the single-digit division loss when two roots have the same branch, and the final coefficient comparison. The analytic bound, the construction of the rational approximation, class field arguments and exact descent from the congruence to a polynomial are paper arguments. Run `python3 -B audit-dyadic-lift.py` for direct arithmetic checks.
