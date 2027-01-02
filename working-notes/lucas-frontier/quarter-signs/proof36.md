# Arithmetic certificates for the prime-index test

[Statement](benchmark36.md) · [Data](certificate36.json) · [Generator](certify36.py) · [Standalone verifier](audit36.py) · [Replay](check-benchmark36.sh)

This computer-assisted proof draft gives the arithmetic inputs to the [Lean matrix test](Directions36.lean). No rank or class-number database is used.

## 1. Bounding the entire rational group

Use $d,e,g,H$ from the statement. Put $K=\mathbb Q(s_1)$ and $D=d+e=2g+2$. The finite branch algebra is $K$ for even $d$ and $K\times\mathbb Q$ for odd $d$, with additional root zero. Both points at infinity are rational. Write $\rho$ for the tuple of branch roots.

### Kummer coordinates and the possible lost bit

Evaluate $x-\rho$ on a degree-zero divisor away from the roots and infinities, modulo squares and common scalars. One can move classes to such divisors by Riemann–Roch. We use the usual hyperelliptic two-descent, as in Poonen and Schaefer, *Explicit descent for Jacobians of cyclic covers of the projective line*. Here are the kernel and pairing details.

Over an algebraic closure $J[2]$ is the even subsets of the roots modulo complementation. Write $M$ for tuples of signs of product one. The exact sequence
$$
 1\longrightarrow\mu_2\longrightarrow M\longrightarrow J[2]\longrightarrow 0
$$
quotients out the diagonal. The Weil pairing pulls back to the binary dot product. The Kummer cocycle is represented by taking square roots of the coordinate values with product prescribed by evaluating $Y$. Indeed the functions $(x-\rho_i)/(x-\rho_j)$ have divisors $2(W_i-W_j)$ for branch points $W_i$. The usual Weil pairing formula with these generating differences gives the ratios of the square-root signs by reciprocity for functions.

After removing common scalars, trivial coordinates can still leave the kernel of $H^1(M)\to H^1(\mu_2^D)$ with permutation action on the factors. This kernel is the cokernel of the product map on invariant signs. It has dimension at most one, zero in the presence of a singleton root.

To bound the rank from the dimension modulo two one must also **subtract rational 2-torsion**. The Galois action has a generator cycling the $d$ conjugate roots. For odd $d$ neither orbit alone has even size and the fixed singleton prevents exchange with the complement. For even $d$ there is one orbit. The only extra invariant class can be represented by alternating roots around the cycle, which has even size exactly when $4\mid d$. Thus there is one bit to subtract at 41 and none at 31.

### Units and signs

Away from $p$ the roots are integral and distinct modulo each place. This follows by factoring trace differences in the cyclotomic field. The $s_i$ are units, being squares of $\zeta_p^{i/2}+\zeta_p^{-i/2}$ with indices modulo $p$. For integral abscissae at most one difference has positive valuation and it has even valuation by the equation. For nonintegral abscissae all valuations agree. Apply this in each point field and take norms. Remove common denominator parities by rational scalars, dividing by the singleton coordinate when present. At $p$ there is one place of $K$ of residue degree one. The norm is square, so its valuation is even too.

For a unit $u$ use its negative signs $N(u)$ in decreasing order of $s_i$ and its digit
$$
 L(u)=\frac{\sigma u-u^2}{2u^2}\bmod2\quad\text{in } B=\mathcal O_K/2,
 \qquad \sigma(\zeta_p)=\zeta_p^2 .
$$
The digit is additive on products and vanishes on squares. Require combined binary rank $d$ for the columns of $-1$ and $1+\sum_{i=1}^j(\zeta_p^i+\zeta_p^{-i})$, $1\le j<d$. These are the real circular units from the odd representatives. By Dirichlet and the prime-conductor circular-unit index formula (Washington, *Introduction to Cyclotomic Fields*, Chapter 8), the class number of $K$ is then odd and the columns generate all unit square classes. Thus they account for all square classes of even finite valuations. This rank hypothesis is checked explicitly, with no assumption that it holds at every prime.

A real point has an even prefix of negative signs, counting the extra zero root last. Nonreal conjugate pairs give no negative signs. Thus consecutive pairs must agree. For odd $d$ the last $K$ sign must be zero after normalization.

### Local tests at two

For each local divisor with digit $v$ the global digit $l$ must satisfy
$$
                           \operatorname{Tr}_{B/\mathbb F_2}(lv)=0.
$$
Indeed the local Kummer image of a principally polarized Jacobian is self-orthogonal under the local Tate pairing by the Kummer sequence and local duality. Pulling the Weil pairing back to $M$ gives the sum of Hilbert symbols in the étale algebra by corestriction. Common scalars pair trivially by the square norm. The singleton has been normalized to one. In an unramified dyadic field the additive Hilbert symbol of units is the residue trace of the product of their digits. After stripping Teichmüller squares, a unit $1+2a$ has digit $\bar a^2$. Squaring preserves the absolute trace, giving the standard unit formula $\operatorname{Tr}(\bar a\bar b)$.

The certificate lists monic polynomials $U$ irreducible modulo two. In each corresponding unramified extension use a root as abscissa. Require $H$ a unit and square modulo eight there, or square modulo four with $H'$ a unit. In the first case lift the square root by Hensel. In the second lift the abscissa with the ordinate fixed and preserve its residue modulo four. Norm the point minus an infinity. The resulting digit is $L(U(s_1)/U(0))$ with singleton and $L(U(s_1))$ up to a constant without it. In the latter case we include the digit of $-1$ by the norm condition, so the sign from the polynomial norm is harmless.

The trace basis $\eta_i=s_i-2$ has $\operatorname{Tr}(\eta_i\eta_j)=\delta_{ij}\bmod2$. The verifier instead computes traces by polynomial remainders. In the odd case digits live in the nondegenerate trace-zero hyperplane of dimension $d-1$. In the even case use the full nondegenerate space of dimension $d$. Mutual orthogonality bounds the independent digits by $\lfloor d/2\rfloor$, attained in both certificates, counting the scalar in the even case. Every further local unit digit of this type belongs to that same span since the span equals its orthogonal complement in the indicated space.

At 31 the surviving unit dimension is five. There is no lost bit. At 41 the dimension is ten, already the dimension after the real signs alone. Quotient out $-1$, allow the lost bit, then subtract the rational 2-torsion bit. The two rank ceilings are therefore five and nine.

## 2. Lower bounds on logarithm dimensions from global divisors

A monic $u$ and polynomial $v$ with $u\mid H-v^2$ prescribe a rational effective divisor $u(x)=0,\ Y=v(x)$. Its geometric points need not be rational. The list is in the function named supports in [the verifier](audit36.py). At 41 the factors of $H-1$ are supplemented by
$$
             u=x^2-7x+11,\qquad v=1312x-3125.
$$

Each record gives multiplicities $E=(b,e_1,\ldots)$ on the positive infinity and these finite divisors, giving an effective divisor $D_E$. Put $T=\prod u_i^{e_i}$ and $2k=\deg T+b+g$. Seek $A+BY$ with $\deg A\le k$, $\deg B\le k-g-1$ vanishing there as a section with poles bounded by $k$ at both infinities. The [search](relations36.py) uses linear interpolation. Its output can be verified entirely modulo 27.

The data are $E,A,B,V,R,Z$, with $R$ monic of degree $g$. The verifier checks
$$
             A^2-HB^2=c T R,\qquad 3\nmid c.
$$
It checks $V^2=H$ and $A+BV=0$ modulo $T$, with $V=v_i$ modulo each active $u_i$, and the analogous identities for $Z$ modulo $R$. The ordinates are units there. Even at collisions the prescribed sheets lift uniquely over nilpotent thickenings. The verifier checks $B$ is invertible modulo $R$, so the residual zeros are on the stated sheet. If $T,R$ overlap, the norm then adds their multiplicities on that sheet. The power series at the positive infinity verifies the first $b$ zeros. The leading unit of the norm gives the exact total order there. Denote the residual divisor by $S_E$.

Thus $D_E+S_E$ is equivalent modulo 27 to $k$ times the sum of the infinities. For a second record $F$ with the same residual divisor modulo three, $S_E-S_F$ is congruent modulo 27 to a rational degree-zero class. The two values of $k$ may differ, so retain the infinity term. Lift both residual divisors locally by lifting their monic polynomials and unit ordinates. The rational class is in the first formal neighborhood. Congruence modulo 27 determines its logarithm divided by three modulo nine by integrality of the invariant differentials.

### Computing the divided logarithm

Write $R_E=U+3D$, $R_F=U$, $M=(R_E+R_F)/2$ in this calculation. Up to common sign and the factor $1/2$ in the differentials, the divided logarithm in position $j$ is the sum of the residues on the chosen sheets of
$$
 x^j\left(\frac{D}{U}-\frac{3D^2}{2U^2}+\frac{3D^3}{U^3}\right)\frac{dx}{Y}
 \pmod9 .
$$
Move $U$ to $U+wD$ for $w\in3\mathbb Z_3$. The derivative of the Abel integral is minus the residue sum with factor $D/(U+wD)$. For distinct roots this follows by implicit differentiation. The formula extends to repeated roots by the polynomial remainder formula for residues, or by continuity from separable lifts. The ordinate lifts on the neighborhoods since $2Y$ is invertible there. Expand the geometric series and integrate from zero to three. After dividing by three all orders $j'\ge4$ disappear since $j'-1-v_3(j')\ge2$. The cubic term survives.

The independent verifier integrates symmetrically from $-3/2$ to $3/2$ with denominator $M+wD$. The numerator is $DM^2+3D^3$ over $M^3$ modulo nine, since $3/4=3\bmod9$. Compute $1/Y$ modulo $M^3$ on the prescribed sheet. For a monic denominator of degree $3g$ the sum of finite residues is the coefficient of degree $3g-1$ in the numerator reduced modulo that denominator.

At 31 the five rows have independent reductions. At 41 the eight rows initially have rank seven. Their combination with coefficients $(0,1,2,2,0,0,1,2)$ is $(3,0,3,0,0,3,6,3,0)$ modulo nine. Divide by three in the rational logarithm span, reduce, and use this row in place of the last one. This uses saturation and makes no divisibility assertion in the rational group. The eight rows are now independent. Appending the last coordinate vector increases both ranks by one. [Lean](Directions36.lean) checks the two right inverses.

## 3. Reproduction

Run $\texttt{sh check-benchmark36.sh}$ with the prior build on $\texttt{LEAN_PATH}$, or run $\texttt{python3 -B audit36.py}$ alone from this directory with SymPy installed. The latter reads the [certificate](certificate36.json) and Lean arrays directly, reconstructs $H$ by the trace recurrence and checks the numerical inputs without importing the generator. Use Python with assertions enabled. The generator uses binomial coefficients, the trace basis, a one-sided logarithm and a separate rational-anchor check via polynomial continued fractions. The continued fractions are auxiliary and unnecessary for the proof.
