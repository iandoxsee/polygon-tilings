# What the second differential can detect

[Previous assessment](scale-review.md) · [Arithmetic comparison](period-bridge.md) · [Census](index-census.md) · [Lean](Anchor.lean) · [Kernel replay](anchor-checks.txt)

**Research draft.** There are two results of different scope. Section 2 gives a necessary condition on a rational Jacobian for every squarefree index above 30 with at least two odd prime factors, in one coefficient and correction case. Sections 3–4 apply the same calculation on smaller curves over number fields to finish the two prime gaps in the earlier census. Those applications depend on several earlier paper arguments. Neither result proves the general conjecture.

The [subsequent test at 42](plane-test.md) shows that the plane in §2 can already be present without a Lucas exception. The subtraction at the even centers has a precedent in the [calculation at 607](twist-exclusion.md).

## 1. Why 30, and what changes?

Write $G_n(X)=\prod_i(X-\zeta_n^i-\zeta_n^{-i})$, one primitive label per inverse pair. Its degree is $d=\varphi(n)/2$. The curve
$$
 \prod_i (1-(2+\zeta_n^i+\zeta_n^{-i})x)=a y^2
$$
for a nonzero signed correction $a$ has genus $\lfloor(d-1)/2\rfloor$ for $n>2$. It is the curve of [the square test](scale-review.md) with $x=Q/P^2$. Degree four at 30 gives genus one. For $n>30$, $\varphi(n)\ge12$ (enumerate $\varphi(n)\le10$ using $p-1\mid\varphi(n)$ for $p\mid n$), so genus is at least two. Genus need not increase monotonically. Faltings gives finiteness for each fixed curve. There is no automatic exclusion of an additional rational point.

The usable change is that near a known point there are now two independent differentials beginning with $dt/(2y)$ and $t\,dt/(2y)$. The first records displacement and the second records a quadratic term. A second known point at exactly the right distance lets us cancel the first displacement modulo four. A putative point closer in would force an additional direction in the logarithms of global points.

## 2. A criterion over the rationals, without circular-unit hypotheses

Suppose $n>30$ is squarefree with at least two distinct odd prime factors, $P$ even, $P,Q$ admissible as in [the census](index-census.md). Assume the correction in [the exact square criterion](squarefree-frontier.md) is 1. Let $C:y^2=G_n(z)$, $J=\operatorname{Jac}(C)$, $g=d/2-1$. Use the basis $(z+2)^j dz/(2y)$ for $0\le j<g$ and write
$$
 V=\operatorname{span}_{\mathbb Q_2}\log J(\mathbb Q),\qquad
 L=V\cap\mathbb Z_2^g .
$$
The logarithm can be defined on the compact local group by taking a multiple in an open formal neighborhood and dividing the result by the same integer.

**Necessary condition for failure.** The image of $L$ modulo two contains **both** $e_0$ and $e_1$. Consequently a witness exists if the rank of $J(\mathbb Q)$ is below two, or more generally if an integral differential annihilating the global logarithms has an odd coefficient in either of the first two positions. This tests a specified plane, even if the rank is large. It requires a certified upper constraint on $V$. Computing some global points only gives a lower bound.

**Proof.** Here $d$ is even and $G_n(2)=G_n(-2)=1$ by evaluating $\Phi_n$ at $\pm1$. The traces stay distinct modulo two since the odd part of the conductor is preserved and equality of two traces identifies the roots up to inversion. For even $n$ use that the labels reduce bijectively to primitive labels at the odd part. Put $z=P^2/Q-2$. Absence of a witness forces $Q^dG_n(z)=\pm Y^2$ by the cyclotomic factorization and square criterion. As $Q$ is odd, $z$ agrees with one of $c=\pm2$ modulo eight, so $G_n(z)\equiv1\bmod8$ and the sign is positive. In a corrected case the same argument requires the signed correction to be $1\bmod8$, but the point would be on a twist and the rest of this proof need not apply.

Take $F(t)=G_n(c+t)$. We have $F(0)=F(-2c)=1$ and $4\mid F'(0)$ by subtraction. The second known point is at $t=4b=-2c$ with $b=\pm1$. The candidate is at $t=2^m q$ for $m\ge3$, $q$ a dyadic unit. The excluded $z=\pm2$ would give $P=0$ or a repeated characteristic root. Choose ordinates on the branch at $+1$, which is possible over $\mathbb Q$ by changing signs. At $4b$ this branch has value $+1$ since it is $1\bmod4$.

Use the expansion below with the **positive** integral sign in the basis $(z-c)^j dz/(2y)$. Let $R$ be the logarithm of the second known point minus the center, and $W$ that of the candidate minus the center divided by $2^{m-2}$. Both vectors belong to $V$ in this basis. Modulo eight,
$$
 W\equiv(2q,0,\ldots),\qquad R\equiv(2b,4b^2,0,\ldots).
$$
Thus $W/2$ and $(W-R)/4$ are integral, reducing to $e_0$ and $e_1$ plus a possible multiple of $e_0$. Translation between centers changes the differential basis by a matrix congruent to the identity modulo two. This proves the claim. These divisions take place in a vector space. No divisibility in the Mordell–Weil group is assumed here.

### Expansion used in both arguments

Work over a finite unramified extension of $\mathbb Q_2$ and write $F(t)=1-S_0t+O(t^2)$ integral with $2\mid S_0$. In both uses the double cover is monic of even degree in an affine chart with distinct roots modulo two. Use the formal Picard model and integral logarithm of [orbit descent §§4–5](orbit-descent.md). For the calculation over the rationals the affine coordinate is $z$ on the base line. For the orbit curve it is $x=1/t$ and the differentials are in reverse order with a minus sign. The special fiber is geometrically integral. Its involution is trivial, so doubling is zero on its connected Picard group by moving divisors to smooth points. This gives an integral inverse logarithm on $2\mathcal O^g$ as in that argument.

The analytic branch through 1 has Abel logarithm up to the common sign
$$
 I_j(t)=\int_0^t u^j F(u)^{-1/2}\,du/2.
$$
For $\ell\ge1$ the coefficient of degree $\ell$ in $F^{-1/2}$ has valuation at least $1-\ell$. Indeed in the term of order $r>0$ in $F-1$ the denominator costs at most $2r-1$ bits by evenness of $\binom{2r}r$, and at least $\max(0,2r-\ell)$ linear factors each restore one bit. The linear coefficient is $S_0/2$. At $t=4X$ each term with $\ell\ge2$ after integration has valuation at least
$$
 2j+\ell+2-v_2(j+\ell+1)\ge3.
$$
These bounds tend to infinity. The constant and linear terms give
$$
 I(4b)\equiv(2b+2S_0 b^2,4b^2,0,\ldots)\pmod 8.
$$
At $2^m q$, dividing by $2^{m-2}$ gains $(m-2)(j+\ell)$ bits relative to $4q$, so the result is $(2q,0,\ldots)$ modulo eight for $m\ge3$. The integrated series map the entire closed disk into the domain of the inverse formal logarithm. Composing with it agrees with the Abel map near zero by the differentials, hence throughout the disk by analytic identity, including when the center reduces to a singular point.

## 3. A global point to use when the first test vanishes

Now use the [two-orbit setup](orbit-descent.md) with a single dyadic place, prime conductor $p$, odd $h>1$ and $H$ of order $h$ in the group generated by doubling. The starting square ratios and projected rank will be supplied [separately](period-bridge.md). Put $I=H\cup kH$, $M=K^H$, $c=\pm2$, $a_i=1/(\eta_i-c)$ and
$$
 F(t)=\prod_{i\in I}(1-ta_i),\qquad S_0=\sum_{i\in I}a_i.
$$
On the orbit curve $y^2=\prod_{i\in I}(x-a_i)$ of genus $h-1$, the input at $t=1/x$ uses the ordinate $yt^h$. Write $e,e'$ for the last and penultimate coordinate vectors in the usual ordering by increasing powers of $x$.

**Suppose $S_0\equiv0\bmod2$.** The older second test uses the difference of the two infinities when $S_0\equiv1$. Here use the point at $t=-2c=4b$ instead. Indeed
$$
 F(-2c)=\prod_{i\in I}\frac{\eta_i+c}{\eta_i-c}
$$
is square in $K$. Each $2+\eta_i$ is square and all $2-\eta_i$ have the same square class by the sine quotient. The signs cancel since $|I|$ is even. Odd degree descends the square to $M$. At the sole dyadic place choose the sign on the analytic branch and write $Z$ for the point minus $\infty^+$ in the Jacobian.

The hypothetical deep point gives a **global** $W$ after $m-2$ successive halvings, by [orbit descent §§3–6](orbit-descent.md) and [the local formulas](closed-orbit.md). Indeed the one place allows choosing the branch globally, there is no local rational 2-torsion, and each prescribed formal half is the unique local half. The projected rank and cancellation give a global half at each step. For the last step every point of the first formal neighborhood is locally divisible by two by the Artin–Schreier criterion. Thus the digits of the half of $W$ must pass the real sign test.

In logarithm coordinates modulo eight the expansion gives
$$
 \log W\equiv-2q e,\qquad \log Z\equiv-(2b+2S_0 b^2)e-4b^2 e'.
$$
Hence $W-Z$ lies in the second formal neighborhood. Divide it globally once more, obtaining a point in the first neighborhood. Its leading vector, the log divided by two modulo two, is
$$
 e'+(\rho+\epsilon)e,\qquad
 \rho=S_0/2\bmod2,\qquad \epsilon=(b-q)/2\bmod2\in\mathbb F_2.
$$
Here $b^2=1$. In the program $\rho^2=\delta S_0=(\sigma S_0-S_0^2)/2\bmod2$ because $\sigma$ lifts Frobenius. The [Lean coordinate identities](Anchor.lean) check the cancellation conditional on the expansions and divisibility.

This new point itself must have a global half. If the test on $e$ already passed, the unknown bit $\epsilon$ cannot affect the outcome, by binary linearity. A mismatch on $e'+\rho e$ rules out the candidate. This gives the same computational expression as the older second test, with a different global divisor and proof. Genus one has no $e'$ coordinate.

## 4. Two applications

**Proposed all-height theorem.** For $p=827,941$, every $2^a p^b$ with $a\ge0$, $b\ge1$ has an odd primitive divisor outside the discriminant occurring to odd multiplicity, for every admissible Lucas pair.

Use the [arithmetic proof](period-bridge.md) to obtain the two orbits for both $p,2p$ and dispatch $Q\equiv2\bmod4$. The remaining centers and depths are exactly those of [orbit descent §2](orbit-descent.md). The product of the factors is a square in $K$ by their square ratios and even number, hence in $M$ by odd degree. This supplies the global input point. Apply the one-place tests in §§3–6 there, with [the closed local calculation](closed-orbit.md). A pair of consecutive roots bounding a negative interval must have matching signs for a global half. The following numbers count violated comparisons over the real embeddings of $M$.

| $p$ | Center | Deep, first | Deep, second if needed | Shallow |
|---:|:---:|---:|---:|---:|
|827|$\infty$|192| |188|
|827|$1,-1$ each|214| |214|
|827|$2,-2$ each|0|204|not needed|
|941|$\infty$|236| |224|
|941|$1$|0|240|220|
|941|$-1$|0|244|216|
|941|$2,-2$ each|0|248|not needed|

At 827 the two even centers have $S_0$ even, requiring §3. At 941 all four finite centers have $S_0\equiv1$ and use the older difference of infinities. Each applicable row therefore contradicts global divisibility. Sampling with the same prime support gives the claimed powers by [the earlier transfer](FiveStops.lean).

[Polynomial calculation](wide-local.py) · [Output](wide-local.txt) · [Trace-basis calculation](audit-wide-local.py) · [Output](audit-wide-local.txt). Run both with Python 3.10+ and assertions enabled, with SymPy installed. The first calls [closed-orbit.py](closed-orbit.py). The second independently computes the projected rank, sign recovery, root ordering and Artin–Schreier calculation in the trace basis. Both use the same mathematical local theorem. The point construction, integral model, global descent and number-field computations are outside Lean.

The next general target is to constrain the plane in §2 using a descent on the original Jacobian or a quotient. There is no established bound excluding it uniformly, and the argument in §2 does not handle the other twists or odd $P$. The period arithmetic also needs new input when the conductor changes.
