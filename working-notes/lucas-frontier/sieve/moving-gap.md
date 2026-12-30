# Removing the generator test for mixed squarefree indices

**Paper draft for review.** Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex contributed to the proof and checks. We use the arithmetic from [the opposite-sign comparison](opposite-sign.md), the interval rank bound from [rank-cover](rank-cover.md) and the lattice lift from [anchor rotations](anchor-rotations.md). The crucial simplification here is that one angle is fixed and irrational. We only need the first half of the lattice argument. This removes both forbidden dilation ratios and the need for three to generate the group.

We start with odd coefficients and a squarefree index. [Section 6](#6-varying-the-coefficient-class-pivot-and-sampling-exponent) allows all nonreal coefficient classes, the prime three, a smaller pivot and a growing repeated part.

![What the period test measures at the pivot prime 163](moving-gap.svg)

Fix odd coprime integers $P,Q$ with $P^2<4Q$ and nontorsion ratio of the characteristic roots $a,b$. Write $n=qk$ or $2qk$, with $q$ the largest odd prime, $k>1$ squarefree, $(k,6q)=1$. Write $G=\mathbb F_q^\times/\{\pm1\}$, $d=|G|$, $\delta$ the deficiency of the binary span of the signatures of real sine units, their translates and constants at $q$. Let $t$ be the [signature period](sparse-steps.md#2-the-period-from-a-single-prime), the order of $X$ modulo $\gcd(R_g(X),X^d-1)$ for a primitive-root sign row $R_g$, with $t=1$ for trivial gcd. Write $\mathcal D=\{e:e\mid k\}$ viewed in $G$.

**Claim.** Suppose $\omega(k)$ stays bounded and the divisors in $\mathcal D$ are distinct in $G$. Every sufficiently late failure requires all of the following.

1. $\delta\gg_{\omega(k)}\sqrt q$.
2. The subgroup of order $d/t$ lies inside $\mathcal D/\mathcal D$. In particular $d/t\le 3^{\omega(k)}$.
3. If some power of two is $-1$ modulo the odd part of $d$, then $d$ is even and the involution of $G$ belongs to $\mathcal D/\mathcal D$.

For $k=p<q$ prime the distinctness is automatic. For every sufficiently large failing pair $p<q$, we must have $t=d$ or $t=d/2$ with $p^2\equiv-1\bmod q$. Indeed the ratio set is $1,p,1/p$ and could accommodate a subgroup of size three only if $p$ has order three in $G$. Section 4 excludes this possibility. There is no spacing restriction. The argument does not assume any observed distribution of ranks or periods.

## 1. The projected word

Let $\sigma=1$ for $n=qk$ and $-1$ for $n=2qk$, $z=\sigma b/a$. Define $\beta_e=\|e\beta\|$ with $\beta\in(0,1/2)$ given by $z+z^{-1}=2\cos(2\pi\beta)$. Thus $\beta$ is fixed and irrational after passing to a fixed parity. Write $j_e=\lfloor q\beta_e\rfloor$, $s=\lfloor q/r\rfloor$, where $r=3$ if $z+z^{-1}\equiv-1\bmod4$ and $r=6$ otherwise. For nonzero residues let $f_j$ indicate the first $j$ folded positions. Set
$$
       Y(x)=\sum_{e\mid k}(f_{j_e}+f_s)(ex)\pmod2 .
$$

At a failure the factors $D_i$ and units $H_i$ of [opposite-sign §§1 and 4](opposite-sign.md) give precisely this adjusted sign word. Indeed
$$
 D_i=Q^{\varphi(k)}\prod_{e\mid k}
          (z^e+z^{-e}-\eta_{ei})^{\mu(k/e)},\qquad
 H_i=\prod_{e\mid k}(2\cos(2\pi/r)-\eta_{ei})^{\mu(k/e)} .
$$
The unit comparison pairs every translate of $Y$ constantly with every sine row. More explicitly write $B=D_1/H_1$ and $E$ for its valuation parity at the unique prime above $q$. All other valuations are even and $B\equiv1\bmod4$ at two since $\varphi(k)$ is even. For any unit $u$, Hilbert reciprocity with $B$ gives $\langle Y,\operatorname{sign}(u)\rangle=E\sum_i\operatorname{sign}_i(u)$ in bits. Indeed at $q$ the residue norm of $u$ is $u^d$ in $\mathbb F_q$, the quadratic character. Thus $Y'=Y+E\mathbf1$ lies in the signature orthogonal space, as do all translates. Its period divides $t$ by the polynomial gcd calculation: orthogonality gives $Y'(X)R_g(X^{-1})=0$ modulo $X^d-1$, and the reversed gcd still divides $X^t-1$.

Moreover $Y'$ has zero correlation with each translate of itself. Pair $B$ with each conjugate. At $q$ the conjugate divided by $B$ is square by total ramification and the real sine identity for ratios of conjugates of $2-\eta_1$. Thus the local symbol equals $(B,-1)$, of bit $Ed$ modulo two. All other finite symbols are trivial. This proves the assertion by expanding the shifted correlation. These calculations also apply when $E=1$.

## 2. A fixed irrational cutoff survives

The following lemma permits arbitrary moving cutoffs in all the other terms. For bounded $l$ let $a_i\in G$ be distinct, $1\le i\le l$. Suppose $j_1=\lfloor q\beta\rfloor$ for a fixed irrational $\beta\in(0,1/2)$, and $0\le j_i\le d$ arbitrary for $i>1$. Then
$$
        \sum_i(f_{j_i}+f_s)(x/a_i)
$$
is nonconstant on nonzero residues once $q$ is sufficiently large. No condition excludes ratios two or five. The list of reference cutoffs may also use either reference separately for each term, or the empty prefix.

For a proof, assume constancy. As in [anchor rotations §§1–2](anchor-rotations.md), evaluate the sum against $X^{6x}$ at all nonidentity $q$th roots in characteristic two. With $P_b=X^b+X^{-b}$ we obtain
$$
       \sum_i \frac{P_{c_i}+P_{a_i v}}{P_{3a_i}}=C,
       \quad c_i=3(2j_i+1)a_i,\quad v=1\ (r=3),\ 2\ (r=6)
$$
for a constant bit $C$. Clearing denominators gives zero at $1$ too. Hence the formal exponents of the expanded sum can be paired modulo $q$. Lift by using $2l$ basis vectors for the $a_i,c_i$ and taking the quotient over $\mathbb Q$ by differences of paired exponents. Each such row has length at most $6\sqrt l$, so nonzero pivot minors have magnitude at most $M=(6\sqrt l)^{2l}$. For $q>M$ the generated lattice in this quotient evaluates back modulo $q$ by Cramer's rule. In particular the denominator vectors remain distinct up to sign and nonzero. We have a Laurent rational identity in this lattice.

Group denominators by rational direction. Each group sums to a Laurent polynomial since no prime factor of its denominators divides a denominator in a different direction. Indeed take a primitive generator of this line as the first lattice basis vector, with variable $Z$. Denominator factors all have the form $Z-\xi$ up to units after extending scalars. No denominator in another direction vanishes identically on specializing $Z$ to $\xi$.

In the group containing $a_1$, project the numerator exponents to the quotient lattice by this line. In a nonzero coset every contributing numerator contributes just one monomial, since $c_i$ and $-c_i$ have distinct images whenever nonzero. Take the largest absolute denominator length $b$ on this line contributing in this coset. At a primitive root of the odd part of $3b$ the pole has order $2^{1+v_2(b)}$. Every smaller length has strictly lower pole order or none. This is impossible for a Laurent polynomial. Thus $c_1$ is on the line of $a_1$.

Consequently $c_1/a_1$ equals a rational $u/v'$ with numerator and nonzero denominator bounded by $M$. Indeed append one coordinate vector to independent pairing rows and express the other by a nonzero pivot minor. Evaluating back gives $3(2j_1+1)v'\equiv u\pmod q$. On a subsequence $u,v'$ are fixed. Dividing by $q$ shows $6v'\beta$ is an integer, impossible.

## 3. Deductions

Apply §2 to $Y$ using $a_i=1/e$. This gives nonconstancy. Since the translated span of $Y'$ has dimension at most $\delta$, [rank-cover](rank-cover.md) gives the first condition: each summand uses at most two cyclic intervals of step $1/e$ if zero is included in each symmetric prefix before subtraction. If a period $h\in G$ lies outside $\mathcal D/\mathcal D$, the equality $Y(hx)+Y(x)=0$ contradicts §2 applied to the doubled list. This proves the second condition. Finally the self-correlation identity says $Y'(X)Y'(X^{-1})=0$ modulo $X^d-1$. Under the stated inversion hypothesis, each odd-order root is Frobenius-conjugate to its inverse, so $Y'$ vanishes there to at least half the multiplicity rounded up. Thus for odd $d$ it is zero, impossible. For even $d$ it is invariant under the involution, which therefore lies in the ratio set.

The argument proving conditions 2 and 3 admits unbounded $\omega(k)$ if $l\log(2l)=o(\log q)$ for $l=2^{1+\omega(k)}$. Indeed the same minor bound gives $M=q^{o(1)}$, whereas $\|6v'\beta\|\le(M+3M)/q$ contradicts a fixed power lower bound in $|v'|$ from the standard linear forms in two logarithms applied to the fixed algebraic nonroot of unity $z$ and $-1$. Alternatively for bounded $l$ only irrationality is needed.

## 4. The order-three exception for two primes

If $k=p$ and $p$ has order three in $G$, a nontrivial subgroup inside the ratio set could have order three. The period calculation still yields a repeated slope in $Y(x)+Y(px)$. The two singleton multipliers outside the repeated one are $p^2$ and $1$. More explicitly $Y(x)=A(x)+B(px)$ with $A=f_{j_1}+f_s$, $B=f_{j_p}+f_s$. Periodicity implies $A(x)+B(p^2 x)=(A+B)(px)$. Perform the lift of §2 on these four terms, allowing the repeated denominator at the middle multiplier. The line containing the denominator for $A(x)$ has only that one term. Indeed collinearity with either other denominator would express an element of order three in $G$ as a rational number of bounded height modulo $q$, by the same minor argument. Its sixth power is one, so for sufficiently large $q$ the rational itself must equal $1$ or $-1$, impossible. On the singleton line the off-line numerator pole argument still applies with no change. This contradicts irrationality for $A$.

## 5. Removing small factors before applying inversion

More generally take any subgroup $H\subseteq G$ of bounded order and suppose some power of 2 acts by inversion modulo the odd part of $[G:H]$. Put $J=H$ for odd index and let $J/H$ have order two for even index. A late failure requires
$$
             (\mathcal D/\mathcal D)\cap J\ne\{1\}.
$$
In fact project $Y'$ by summing over the fibers to $G/H$. Projection is a ring homomorphism commuting with inversion, so zero autocorrelation persists. The preceding argument on this quotient makes the projection zero for odd index or invariant by the involution for even index. Thus $\sum_{a\in J}Y(ax)$ is constant. If the intersection were trivial the full list of denominator steps $1/(ae)$, $a\in J,e\mid k$, would be distinct up to sign and §2 would contradict that constancy. As above the size of $J$ may grow if $l=|J|2^{\omega(k)}$ satisfies $l\log(2l)=o(\log q)$.

For $k=p$ this projection requires $p\in J$, hence $p^{2|J|}\equiv1\pmod q$. In the special case $p^2\equiv-1\bmod q$ and $p>3$ we can also use $p$ as a second pivot when $p$ tends to infinity. Indeed $r=(p^2+1)/q$ lies between $2$ and $p-2$ since $q\ge p+2$ and $p^2+1<(p-1)(p+2)$ for $p>3$. Thus $q\not\equiv\pm1\bmod p$. So a prime above $q$ cannot divide the cyclotomic factor by the order argument. This is the only point at which the largest prime was needed in §1. With the two roles interchanged, $1,q$ are distinct in the folded group modulo $p$ and the three tests in §3 apply.

**Checks.** Run `python3 audit_moving_gap.py` with SymPy. The companion audit compares 2,352 trace projections with direct sign counts and checks the period implication on full orthogonal spaces of deficiency at most ten for the primes considered. The comparison uses floating-point angles and integer residues. An additional 1,071 exact rational-angle comparisons cover the changed references of §6. These finite diagnostics do not establish the asymptotic assertions. The lattice argument and number-field inputs remain paper proofs.

## 6. Varying the coefficient class, pivot and sampling exponent

Here are extensions to the claim above. We continue to require distinct divisor residues up to sign and bounded $\omega(k)$. A witness means first occurrence of a prime outside $P^2-4Q$ to odd order in $U_0=0,U_1=1,U_{j+2}=P U_{j+1}-Q U_j$.

**Squarefree indices.** Take any fixed nonzero coprime integer coefficients with nonreal roots of nontorsion ratio. The three necessary conditions continue to hold when $3\mid k$ and when either coefficient is even. For $Q\equiv2\bmod4$ the [stronger squarefree theorem](squarefree-complete.md) already excludes failure above 30. For the others we give the details below. The pivot $q$ can be **any growing odd prime** of the support satisfying the distinctness requirement. For a smaller pivot, every other odd prime $r\mid k$ satisfies $r\not\equiv\pm1\bmod q$. It therefore cannot divide $C_n$, since the reduced order would be divisible by $q$ and divide $r\pm1$. This replaces the original largest-prime requirement.

For odd coefficients keep $H_i$ but replace the constant trace in each term by $w^e+w^{-e}$ for $w$ of order $r=3$ or $6$ as in §1. The factors with $3\mid e$ have trace $2$ or $-2$, hence contribute constant signs, so their reference prefixes are omitted up to constants. These factors are units away from $q$ by the sine formulas for $2\pm\eta_{ei}$. The parity $E$ includes any valuation they introduce at $q$. The congruence at two persists by substituting into the integral trace polynomial, since the reference trace agrees modulo four and the denominator is a dyadic unit.

For even $P$ the trace $z+z^{-1}$ is $2\bmod4$. Take $w=1$ in every term, so all reference prefixes disappear. For $4\mid Q$ take $H_i=1$ directly. One root is a dyadic unit and the other is divisible by four, so $D_i$ is congruent to the unit root raised to $2\varphi(k)$, hence to one modulo four (the roots split at two). For all these cases §1 applies with any constant sign absorbed in the word. At two no factor vanishes since the surviving $q$ component has order $q>3$ there. In §2 a missing reference prefix can be taken to be $f_0$, which simply sets $v=3$ in that term. The proof allows a different $v$ in each term because these reference exponents always lie on the denominator line. The order-three calculation of §4 permits different reference prefixes in $A$ and $B$.

**A growing repeated part.** There is also a constant $\kappa>0$ depending only on $P,Q$ such that the three conditions still hold with
$$
     \operatorname{rad}(n)=qk\ \text{or}\ 2qk,\qquad
            u=n/\operatorname{rad}(n)\le q^\kappa .
$$
Here $q$ tends to infinity. Use the sampled roots $a^u,b^u$ and apply the [sampling implication](index-reduction.md) to their squarefree target. The new coefficients $a^u+b^u,Q^u$ are coprime by reduction at primes of $Q$. A witness there has order equal to the radical for the sampled ratio. The original order divides $n$, and for every prime of $n$ its exponent must be the full one since powering by $u$ leaves one copy. Thus the original order is $n$ and the witness valuation is unchanged by $U_n=U_u U_{\operatorname{rad}(n)}(a^u+b^u,Q^u)$. The original discriminant divides the sampled one. This proves precisely the failure implication required. All local comparisons above are uniform in the sampled coefficients.

Only the irrationality argument in §2 requires extra work. Write $b/a=\exp(2\pi i\theta)$. The sampled cutoff $\beta$ is the distance of $u\theta$ or $u\theta+1/2$ to an integer. A nonzero pivot minor and collinearity would imply
$$
             \|6v'u\theta\|\le 4M/q,\qquad 1\le |v'|\le M.
$$
By the two-logarithm case of the Baker–Wüstholz theorem, $\|j\theta\|\gg_{P,Q} |j|^{-C}$ for some $C\ge1$ and every nonzero integer $j$. Indeed use fixed logarithms of $b/a$ and $-1$ with coefficients $j$ and minus twice a nearest integer to $j\theta$. The form is nonzero by nontorsion. Take $\kappa=1/(2C)$. Even with $M=q^{o(1)}$ this contradicts the displayed upper bound. Thus the growth allowance for the number of terms in the period and quotient tests persists too. No useful numerical value of $\kappa$ is asserted.

For the logarithm estimate see A. Baker and G. Wüstholz, “Logarithmic forms and group varieties”, *Journal für die reine und angewandte Mathematik* **442** (1993), 19–62. The fixed-angle assertion uses only irrationality.
