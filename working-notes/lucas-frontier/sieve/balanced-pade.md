# A witness when the repeated part is large

**Proposed theorem for independent review.** Fix nonzero coprime integers $P,Q$ with $\Delta=P^2-4Q>0$. Let $U_0=0$, $U_1=1$ and $U_{k+2}=PU_{k+1}-QU_k$. There is a constant $C=C(P,Q)$ such that, writing $m=\operatorname{rad}(n)$ for the product of the distinct primes of $n$, every sufficiently large index satisfying
$$
 t=\frac n m \ \ge\ C\varphi(m) \tag{1}
$$
has a prime outside $\Delta$ dividing $U_n$ to an odd exponent and dividing no earlier positive-index term.

In particular, the conclusion holds for every $p^a$ and $2p^a$ with $p$ a sufficiently large odd prime and **every $a\ge3$**. The primes of $n$ can vary freely and their number is unrestricted. Every sufficiently large integer in which all prime exponents are at least three qualifies. More generally, all sufficiently large $n$ with $n\ge m^{2+\varepsilon}$ qualify for any fixed $\varepsilon>0$. For example, $(pq)^3$ with two unrelated growing primes is covered. The estimate leaves $p^2$ open in general since $t/\varphi(m)$ is then bounded. The threshold depends on the sequence.

**Idea.** The homogeneous cyclotomic factor becomes a polynomial of degree at most $\varphi(m)$ evaluated at a rational number small at several places. A rational square root would have a choice of two signs at each place. Their total logarithmic weight is fixed. One sign necessarily gets **more than half** the weight, enough for a Padé approximation to force an exact rational relation. Its coefficients are too small to admit a rational root with such a large denominator. The strict imbalance matters. For integer characteristic roots a different rational coordinate prevents a tie.

![The real and 3-adic places give two possible weight distributions when the roots are 3 plus or minus the square root of six.](balanced-pade.svg)

## 1. A rational square obstruction

Fix an integer $b\ne0$ and real $H>|b|$. Assume
$$
 H\ne u^2\quad\text{for every positive divisor }u\mid |b|. \tag{2}
$$
Let $t$ be a positive integer, let $D$ be a positive integer prime to $b$ with $|\log D-t\log H|\le2$, and put $z=b^t/D$. Let $F\in\mathbb Z[X]$ have degree $d\ge1$, constant term one, simple roots and no complex root of absolute value less than $1/4$.

**Lemma.** There is a constant $C_0(b,H)$ such that $F(z)$ cannot be a rational square if $t\ge C_0 d$.

*The signs.* Use the real place and the primes $q\mid b$, with $|q|_q=1/q$. Their weights are
$$
 w_\infty=\log(H/|b|),\qquad w_q=v_q(b)\log q.
$$
At each place $v$ we have $\log |z|_v=-tw_v+O(1)$ and the weights sum to $\log H$. Every subset has weight $\log u$ or $\log H-\log u$ for a divisor $u$ in (2). Put
$$
 \delta=\min_{u\mid |b|,\ u>0}\left|\log u-\tfrac12\log H\right|>0 .
$$

Write $f=\sqrt{F}$ for the power series at zero with $f(0)=1$. For large $t$ it converges at $z$ at every indicated place, as verified below. If $F(z)=y^2$ for rational $y$, then $f(z)=\pm y$ at each place. One choice of $\sigma\in\{1,-1\}$ has $f(z)=\sigma y$ at places of total weight at least $\frac12\log H+\delta$. We need no information about the individual choices, including the sign at the real place.

*Small coefficients.* Fix $0<\eta<1/2$. For any $r\ge d$ put $s=\lfloor(2-\eta)r\rfloor$. There are integer polynomials $A,B$ of degrees at most $r$, not both zero, with coefficients of absolute value $\le\exp(O_\eta(r))$ and
$$
 A(X)-B(X)f(X)=O(X^s) \tag{3}
$$
as formal series. Here and below all bounds are uniform in $F$ and $d$ under the stated hypotheses.

Indeed $|F(X)|\le(1+4|X|)^d$ by the root bound. On the circle of radius $1/8$ the analytic square root has absolute value at most $2^d$, so $|[X^j]f|\le 8^j2^d$. Also $4^j[X^j]f$ is integral by expanding $(1+(F-1))^{1/2}$, using $4^i\binom{1/2}{i}\in\mathbb Z$ from the central binomial coefficient identity. Thus the $s$ linear conditions in (3) on $2r+2$ unknowns have integral coefficients of size $\exp(O(r))$ after clearing denominators. Give each unknown values from 0 to $K$. There are at most $(K\exp(O(r)))^s$ output vectors for $K\ge1$. For $K=\lceil\exp(C_\eta r)\rceil$ with $C_\eta$ large, this is less than $(K+1)^{2r+2}$ since $2r+2-s\ge\eta r$. Subtract two inputs with the same output.

*Local estimates.* At the real place $|z|\le1/16$ for large $t$, so at a matching sign (3) gives $|A(z)-\sigma yB(z)|\le\exp(O_\eta(r))|z|^s$ by the coefficient bounds and the geometric series. At a nonmatching sign the same bound holds with the last factor omitted. At a prime $q\mid b$, the coefficients of $f$ have $q$-adic absolute value at most $|4|_q^{-j}$. Hence the series converges for large $t$ and the bound at a matching sign is $|4|_q^{-s}|z|_q^s$ by the ultrametric inequality. At the other primes dividing $b$, $y^2=F(z)$ is integral locally and the bound is one.

*An integer forced to vanish.* Since $D^d F(z)$ is integral, $D^d y$ is integral. Thus
$$
 Z=D^{r+d}(A(z)-\sigma y B(z))
$$
is an integer. If nonzero its real absolute value times the product of its $q$-adic absolute values over $q\mid b$ is at least one. But the logarithm of this product is at most
$$
 t\big((r+d)\log H-s(\tfrac12\log H+\delta)\big)+O_{\eta,b,H}(r).
$$
Choose $\eta$ so small that $(2-\eta)(\tfrac12\log H+\delta)>\log H+\delta$. Then choose $r=\lceil K_0 d\rceil$ with $K_0$ sufficiently large in terms of $H,\delta$ that the bracket is at most $-\delta r/2$, including the rounding of $s$. This proves $Z=0$ for all sufficiently large $t$.

*The rational root.* Now $A^2-FB^2$ vanishes at $z$. This integer polynomial is nonzero since $F$ has a simple root. Its coefficients have absolute values $\le\exp(O_\eta(r))$ by the root bound and the coefficient estimates above. Its leading coefficient must be divisible by $D$ since $(b,D)=1$. This contradicts $\log D\ge t\log H-2$ once $t\ge C_0 d$ for a sufficiently large constant. This proves the lemma.

## 2. Two choices of rational coordinate

Normalize $P>0$ by alternating signs. Let $\alpha>\lvert\beta\rvert$ be the roots of $X^2-PX+Q$, so $\alpha>1$. For $m>2$ let $\Phi_m(X,Y)$ denote the homogeneous cyclotomic polynomial. We claim
$$
 C_n=\Phi_n(\alpha,\beta)=\Phi_m(\alpha^t,\beta^t)
$$
is nonsquare under (1), with $C$ sufficiently large. The identity follows since $t=n/m$ and every prime of $t$ divides $m$. Put $2h=\varphi(m)$.

**Nonsquare discriminant.** Take $T=\alpha^t+\beta^t$, $D=T^2$, $H=\alpha^2$, $b=Q$. We have $(T,Q)=1$ since $T\equiv P^t$ at each prime of $Q$. The denominator estimate follows from $|\beta/\alpha|<1$. Condition (2) follows from irrationality of $\alpha$. Pair inverse roots of unity in $\Phi_m$ to obtain
$$
 C_n=T^{2h} F(Q^t/T^2),\qquad
 F(X)=\prod_{\substack{1\le j<m/2\\(j,m)=1}}
      \big(1-(2+2\cos(2\pi j/m))X\big).
$$
The coefficients are integers by Galois invariance and integrality of the traces. All roots are distinct and greater than $1/4$. Apply the lemma with $d=h$.

**Square discriminant.** Here $\alpha,\beta$ are coprime integers. If we kept the previous coordinate, the divisor $u=\alpha$ of $|Q|$ would make (2) false. Instead take $D=\alpha^t$, $H=\alpha$, $b=\beta$. A divisor of $|\beta|$ cannot square to $\alpha>1$ by coprimality. Use
$$
 C_n=\alpha^{2ht} F(\beta^t/\alpha^t),\qquad F(X)=\Phi_m(X,1).
$$
The roots are distinct of absolute value one, and $d=2h$. This proves the claim.

## 3. From a nonsquare to a witness

A prime $\ell\mid C_n$ avoids $Q$, and the reduced root ratio has exact order $n/\ell^{v_\ell(n)}$ by reduction of the cyclotomic polynomial. Thus a prime off the index is a witness if its valuation in $C_n$ is odd, since no proper divisor factor then contributes. For $n$ with at least two distinct odd prime divisors or with $4\mid n$ and an odd divisor greater than one, [the return argument](return-rank.md) shows that failure would require $C_n$ itself to be a square.

The remaining indices are powers of two, odd prime powers $p^a$ and their doubles. At $p^a$ and $2p^a$ the only possible old odd prime $p$ would force the reduced ratio to have order one or two, so $p\mid P\Delta$. At two the reduced ratio, if defined, has order one or three. Thus all remaining possible old-prime cases have prime support in the fixed finite set of divisors of $6P\Delta$. The [fixed-support bound](free-prime.md) deals with these for all sufficiently large $n$. This finishes the conditional assembly from the earlier drafts. The nonsquare obstruction in §§1–2 is independent of those drafts.

The argument uses the two *unequal* absolute values of the characteristic roots. It gives no complex-root theorem. It does not prove [Granville's conjecture, §7](https://arxiv.org/abs/1212.6306). The proof is on paper, with no claim of formal verification or priority. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.

## Integer checks

Run `python3 -B audit_balanced_pade.py` with SymPy installed. The [script](audit_balanced_pade.py) compares the coordinate polynomials to independent Möbius products of Lucas terms in 10,366 cases, including 1,752 with integral characteristic roots. It checks 1,878 coefficients for the asserted denominator and size bounds. The sample includes 28 actual squares at small parameters. These checks test identities and leave the asymptotic argument to the proof.

Run `python3 -B audit_balanced_pade.py` with SymPy. The [exact checks](audit_balanced_pade.py) include 10,366 coordinate identities, 28 actual squares at small parameters and 1,878 series coefficients. They do not estimate the threshold.
