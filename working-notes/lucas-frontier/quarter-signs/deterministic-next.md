# A power-residue obstruction on an entire returning ray

**Paper proof for independent review.** Fix nonzero coprime integer Lucas parameters $P,Q$ with nontorsion root ratio. Use $U_0=0,U_1=1,U_{j+2}=P U_{j+1}-Q U_j$, roots $\alpha,\beta$, $\Delta=P^2-4Q$ and $C_n=\Phi_n(\alpha,\beta)$. A witness is a prime avoiding $\Delta$ which first divides $U_n$ there and occurs to odd multiplicity.

The key upstream tools at [83fa553](https://github.com/iandoxsee/polygon-tilings/tree/83fa55397234fdc65609a25753b05e12269300e3/working-notes/lucas-frontier/sieve) are the cyclic field of [Aligned §§1–2,7](../sieve/aligned.md), the sign argument of [Complex Padé §3](../sieve/complex-pade.md) and the forced norm in [Quartic return §§1–4](../sieve/quartic-return.md). The new step is to compare that norm at every prime of a preceding Lucas term, including 2, and keep track of how many index primes act together. No analytic height threshold is used.

## The test

Suppose a prime $q\nmid Q\Delta$ first occurs at $H$, with $H\mid q-1$ and some prime $r>3$ dividing $H$. Write
$$
 k=\operatorname{rad}(H),\quad s=H/k,\quad n=Hq^a,\quad
 t=sq^{a-1},\qquad a\ge1.
$$
Assume $Q$ odd or $8\mid Q^t$. If there is **no** witness at $n$, then

1. $q\equiv1\bmod24$.
2. **Every prime divisor of $2Q U_{6s}$ is a fourth power modulo $q$.** In fact this holds for $2Q U_{6t}$.
3. A higher power $g$ replaces four under the following condition. Take $g\ge4$ a power of two dividing $(q-1)/2$, fix a generator $u$ modulo $q$, and write $r=u^{b_r}\bmod q$ for each prime $r>3$ dividing $k$. It suffices that
$$
                    1+\sum_{r\mid k,\ r>3\ {\rm prime}}
                             \gcd(g,b_r)\ \ge\ g-1.                     \tag{1}
$$

Thus failure of the necessary test at $s$ certifies **every exponent $a$** covered by the parity hypothesis. That includes all $a\ge2$ and, for odd $Q$, all $a\ge1$. For example at $(P,Q)=(3,5)$ the prime $q=8089$ first occurs at $H=1011=3\cdot337$. Two is not a fourth power modulo $q$, so every $1011\cdot8089^a$, $a\ge1$, has a witness. The odd primes of $Q U_6$ pass the fourth-power test here. For $(P,Q)=(1,2)$ at $q=12049$, $H=6024$, $s=4$, two passes but 47 divides $U_{24}$ and fails. Both examples have nonreal roots.

If two distinct primes $r>3$ of $k$ divide $2Q U_{6s}$, apply the test successively at $4,8,16,\ldots$ through the largest power of two dividing $(q-1)/2$. Indeed the previous step gives two summands of size at least $g/2$ in (1). The fourth-power starting case holds since each $r>3$ of $k$ is a square by quadratic reciprocity and $q\equiv1\bmod r$.

## 1. The forced negative norm

Suppose there is no witness. Put $m=kq$. As in [Complex Padé §3](../sieve/complex-pade.md), reduction of cyclotomic factors and lifting at $q$ give $C_n=\pm qY^2$ with $q\nmid Y$. Indeed the only possible old prime is $q$, with valuation one since its order is $H$ and it is odd and unramified. Every other prime of $C_n$ is $\pm1\bmod n$, so $Y^2\equiv1\bmod n$. Reduction of the homogeneous quotient at any $r>3$ of $k$ gives $C_n\equiv1\bmod r$ by Frobenius. The denominator is nonzero since the required order would be divisible by $q>r+1$. Thus $C_n=qY^2$.

For completeness $C_n\equiv1\bmod8$. This is immediate for $8\mid Q^t$ by reducing the roots at 2. Otherwise $Q$ is odd. Write $A_j(X+X^{-1})=X^{-\varphi(j)/2}\Phi_j(X)$ and $L_i(X+X^{-1})=X^i+X^{-i}$. Then $C_n=Q^{t\varphi(m)/2} A_m(y)$ with $y=L_t(P^2/Q-2)$ and $A_m(T)A_k(T)=A_k(L_q(T))$. The power of $Q$ is 1 modulo eight. If $P$ is even then $y\equiv\pm2\bmod8$, and $A_m(\pm2)=1$ since $k$ has a prime above 3. For odd $P$, $y$ is congruent to $\pm2\bmod8$ if $3\mid t$, by $L_3$. Otherwise $y\equiv b\bmod4$ with $b=\pm1$, and $A_k(b)$ is odd by cyclotomic reduction at 2. Since $L_q(b)=b$ and $L'_q(b)=\pm q$, differentiation gives $A_m(b)=1$ and even $A'_m(b)$. This proves the claim. Now $q\equiv1\bmod8$. In the residue field at 3 the reduced roots lie in $\mathbb F_9$, so raising to $q$ fixes both roots since $8\mid q-1$. The quotient of the two homogeneous $\Phi_k$ values at powers $tq,t$ is therefore 1. Its denominator cannot vanish since $k$ has a prime above 3, whereas a nonzero ratio has order dividing eight, and if a root vanishes the other is a unit. Thus $C_n=qY^2\equiv1\bmod3$, giving $q\equiv1\bmod24$.

Fix $g$ as in (1). Let $J$ be the $g$th powers modulo $q$, $I_j=u^jJ$ for $j\bmod g$, and $L=\mathbb Q(\zeta_q)^J$ with generator $\sigma$ induced by $u$. Set $D=\varphi(m)/g$, $z=(\beta/\alpha)^t$ and
$$
 F_j(X)=\prod_{h\in I_j}\prod_{\xi\ {\rm primitive}\ k{\rm th}}(1-\zeta_q^h\xi X),\qquad
 D_j=\alpha^{tD}F_j(z).
$$
These polynomials are reciprocal of even degree. The $D_j$ are conjugates in $L$ and multiply to $C_n$. The finite valuations of $D_1/D_0$ are all even by [Aligned §2](../sieve/aligned.md). In detail, off $q$ distinct pieces cannot vanish together, because their $q$-components are distinct after reduction. The rational norm has even valuations there. At the totally ramified prime above $q$, each $D_j$ has valuation one.

We prove below that $D_1/D_0=\theta^2$ in $L$. Given this, the uniformizer $\pi=\prod_{h\in J}(1-\zeta_q^h)$ gives
$$
       \theta^2\equiv\sigma\pi/\pi\equiv u^{(q-1)/g}\pmod{\mathfrak q}.
$$
Indeed $D_0/\pi$ is a unit. The residue on the right has order $g$, so $N_{L/\mathbb Q}\theta\equiv\theta^g\equiv-1$. Its square is 1, proving norm $-1$.

## 2. Reference values with positive norm

For $w$ any root of unity of order dividing six set $R_j=w^{-D/2}F_j(w)\in L$, since $w+w^{-1}$ is rational. Put
$$
 T_I(X)=X^{-|J|/2}\prod_{h\in I}(1-\zeta_q^h X).
$$
This Laurent polynomial is invariant under inversion. By Möbius inversion
$$
             R_j=\prod_{e\mid k} T_{eI_j}(w^e)^{\mu(k/e)}.
$$
Each $T_I(w^e)$ has norm $q$ or 1, since the norm is the normalized $\Phi_q$ at $w^e$ and $q\equiv1\bmod24$. Also $\prod_j R_j=A_m(w+w^{-1})=1$ by the quotient identity and $k$ having a prime above 3. Thus every $R_j$ is a unit.

Write $k_0$ for the product of primes above 3 in $k$. In the additive square-class group the class of $R_1/R_0$ equals
$$
 (1+\sigma)\prod_{r\mid k_0,\ r\ {\rm prime}}(1+\sigma^{b_r})
       \sum_{e\mid k/k_0}[T_{eI_0}(w^e)] .
$$
This uses $w^r=w^{\pm1}$ for every such $r$. In $\mathbb F_2[\sigma]/((1+\sigma)^g)$ the operator is divisible by $(1+\sigma)^{g-1}$ by (1), so it is zero or the norm operator. Both annihilate the indicated classes, since $\sqrt q\in L$ by the quadratic subfield of the prime cyclotomic field. Hence $R_1/R_0=\eta_w^2$ in $L$. This time $R_0$ is a unit at $\mathfrak q$, so $\eta_w^2\equiv1$ there and the even degree gives $N\eta_w=+1$.

## 3. The dyadic comparison through eight

Let $B_j(T)$ be the polynomial determined by $B_j(X+X^{-1})=X^{-D/2}F_j(X)$. The actual ratio is $B_1(y)/B_0(y)$. For even $P$, or odd $P,Q$ and $3\mid t$, the residue $y\equiv\pm2\bmod8$ gives an immediate match with a reference ratio modulo 8. For $8\mid Q^t$ the unit root to power $t$ gives the ratio 1 modulo 8, so one may take the comparison square root $\eta=1$ directly.

It remains to consider $y\equiv b\bmod4$, $b=w+w^{-1}=\pm1$. In this case the derivative of $B_1/B_0$ at $b$ vanishes modulo two. To see this, work over an unramified dyadic extension containing the roots of unity of odd orders $3,q$. Take logarithmic derivatives with respect to $X$ of the Möbius products at $X=w$, reduce modulo 2, and use $1-w^{-2}\ne0$ in the residue field to pass back to the trace variable. The terms with $e$ even disappear. Those with $3\mid e$ disappear by inversion symmetry at $w^e=\pm1$. For all remaining $e$, the reduced logarithmic derivative of $T_{eI_j}(X^e)$ at $w$ is that of $T_{eI_j}(X)$ at $w$. Indeed for a trace polynomial the chain factor is
$$
                    e\frac{w^e-w^{-e}}{w-w^{-1}}=\pm e\equiv1\bmod2,
$$
and the trace argument is unchanged. Consequently for the ratio the same product of differences as in §2 acts on the list of these logarithmic derivatives indexed by $j$. This is a cyclic shift on the list, with $w$ held fixed. It gives zero or the sum over all cosets. The latter vanishes because the normalized $\Phi_q(X)$ has zero derivative at $w$ modulo two. In $X^{-(q-1)/2}(1-X^q)/(1-X)$ the first exponent is even and $w^{q-1}=1$. All denominators used here are dyadic units. Taylor expansion now gives the desired congruence modulo eight.

In particular the ratio is a square unit modulo four at every dyadic place. Together with even valuations this makes the quadratic extension unramified at every finite place. The odd narrow class number argument of [Aligned §1](../sieve/aligned.md) applies directly. Namely, a nontrivial quadratic character unramified at finite places would give an invariant such character by the cyclic 2-group action. The associated extension is abelian over the rationals, and the inertia at $q$ has index two, giving a quadratic field unramified at all finite primes. This is impossible. Thus the actual ratio is a square in $L$, proving the assertion used in §1.

## 4. The local splitting obstruction

For each odd prime $l\mid Q$ the actual ratio is 1 modulo every place over $l$ by reducing the two roots. At an odd $l\mid U_{6t}$ the reduced $z$ has order dividing six, including order one at a repeated root. Thus its trace agrees with an integral reference trace modulo $l$. The reference values are units, so $D_1/D_0\equiv\eta_w^2$ at every place over $l$, using the same rational trace throughout. The trace is rational modulo $l$ by the recurrence. For $l=2$ we have this congruence modulo eight by §3. Write $\eta$ for the reference root, allowing 1 when appropriate. It has norm $+1$.

At each place above $l$, $\theta/\eta$ is therefore congruent to a sign modulo $l$ for odd $l$, and modulo four for $l=2$. In the latter case the field is unramified at two, and $(x-1)(x+1)\equiv0\bmod8$ implies one factor is divisible by four. Since $N(\theta/\eta)=-1$, the product of the signs over all $g$ conjugates must be negative. If the residue degree were even, every place would occur an even number of times and the product would be positive. The residue degree is a power of two and must therefore be one. This is exactly $l\in J$. Here $q$ cannot occur among the tested primes since $H\nmid6t$.

**Limits and checks.** The argument addresses split returns. It does not handle inert returns or failures with no returning prime. Run `python3 check_deterministic_next.py` to check the two sample ranks, the new residue obstructions, and finite dyadic polynomial comparisons. The class-field and infinite arguments are not Lean verified.
