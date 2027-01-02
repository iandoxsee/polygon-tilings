# A geometric limit on improving the margin by changing the rational map

Write $d=\varphi(n)/2$, $n>30$, $x=Q/P^2$. On the rational $x$-line mark infinity and the $d$ distinct real numbers
$$
 S=\{(2+\zeta+\zeta^{-1})^{-1}:\ \zeta\text{ primitive of order }n\}.
$$
The set $S$ is one Galois orbit since primitive roots are conjugate and each trace identifies exactly one inverse pair. The denominator of $x$ is a square. On the failure hypothesis the primitive homogeneous layer at $(P^2,Q)$ is a square up to sign and index-prime correction. Thus in estimates of radical degree one can charge the orbit $S$ at half its degree, keeping the correction separately, and charge infinity at half degree as well.

Here is a precise limitation for that accounting rule. For a degree-$m$ rational map $f$ over $\mathbb Q$, let $D=f^{-1}\{0,1,\infty\}$ as a set of geometric points. Give points of $D$ weight one except the marked points, which cost one half. If the resulting sum is $W$, then
$$
 m-W\le (d-3)/2=(\varphi(n)-6)/4.
$$
Equality holds exactly when the map branches only above the three target values and $D$ contains every mark. Indeed Riemann–Hurwitz gives $|D|=3m-\sum_{p\in D}(e_p-1)\ge m+2$. Subtract at most $(d+1)/2$.

**The trace map attains this maximum.** It is
$$
 f_n(x)=V_n(1,x)^2/(4x^n),\quad
 f_n(x)-1=(1-4x)U_n(1,x)^2/(4x^n).
$$
For $x=z/(1+z)^2$ this is $(1+z^n)^2/(4z^n)$. Thus its degree is $n$, by degrees of the composition. All critical values belong to the three indicated ones by the same composition, and the marks map into them. Its relative gain is exactly $(\varphi(n)-6)/(4n)$. Composing with increasingly large degree cannot increase the absolute gain and dilutes the maximum relative gain.

**A real obstruction to replacing this by a much smaller map.** Any maximizer has $m\ge2d-2=\varphi(n)-2$. Indeed the $d$ real points in $S$ all map to the same rational target and have equal ramification index by conjugacy. If that index is at least two the claim follows. Otherwise on each of the two neighboring real intervals at least $d$ inverse images of a real target are real, by the inverse function theorem and absence of branching there.

For details, label the $m$ inverse branches on the open upper half-plane, a simply connected unbranched region. Label the lower branches by their conjugates. Along each of the three open real intervals the matching of upper to lower labels is an involution, fixing precisely the real sheets. Together the three involutions act transitively on labels. Indeed any two upper sheets can be joined by a path in the source sphere avoiding the finitely many points of $D$ and crossing the preimage of the real line transversely finitely often. Each crossing applies the matching involution. Their transpositions therefore give a connected graph, requiring at least $m-1$ edges. But the three involutions contribute at most $(m-d)/2+(m-d)/2+m/2$ edges, proving the claim.

This is a geometric degree bound for the stated rule, independent of an abc threshold. It gives no unconditional lower bound on a numerical radical. It leaves open maps exploiting extra restrictions, local cancellation, and arithmetic on other curves.

## A numerical obstruction with a Lean certificate

[MarginAudit28.lean](MarginAudit28.lean) tests whether the necessary inequalities themselves already conflict with admissibility. Put $u=|U_n|$, $v=|V_n|$, $q=|Q|$, $D_0=|P^2-4Q|$, $C=\operatorname{lcm}_{p\mid n}|U_{n/p}|$ over primes. For the reduced trace triple let $R=\operatorname{rad}(abc)$ and $M=(2vqD_0)^2Cu$.

For $(P,Q,n)=(1,2,42)$ one obtains
$$
 u=802165,\quad v=3617721,\quad C=18655,\quad
 a=7u^2,\quad b=v^2,\quad c=2^{44}.
$$
Here $R^{14}<c^{13}$, $R^2\le M<c^2$, yet $R^2\nmid M$. The prime 43 is new and simple. The quality gap exceeds twice $(\varphi(42)-6)/(4\cdot42)$.

The strict quality condition therefore occurs for genuine admissible inputs with a witness. Any general contradiction needs a further condition to distinguish failures. The prime-by-prime argument for the radical bound is sound. Outside $2vqD_0C$, a prime of the reduced product must divide $u$. First-rank divisibility and maximal proper divisor indices force first occurrence at $n$. Failure forces at least two copies in $u$. A prime dividing $C$ already has two copies in $Cu$, and the remaining primes are covered by $(2vqD_0)^2$. The loss of information comes when passing from divisibility to size.

The second Lean certificate, `bothMargins`, also addresses the normalized fourth-power estimate. Take $(P,Q,n)=(1,-4,36)$, so $q=4$, $D_0=17$. Here
$$
 u=123280631024265,\quad v=508299081886897,\quad C=1623801465,
 \quad (a,b,c)=(4\cdot4^{36},17u^2,v^2).
$$
The odd-multiplicity witness test succeeds, and simultaneously
$$
 R^{12}<c^{11},\qquad R^2\le M<c^2,\qquad
 R^4\le64c^3q^4D_0^3C^2<c^4.
$$
In fact the two upper estimates divided by the corresponding powers of $c$ are about $0.01433$ and $0.0008215$. The quality gap again exceeds twice the asymptotic saving $(\varphi(36)-6)/(4\cdot36)$. This refutes a proposed implication from the numerical margins. The effective theorem still applies above its stated threshold.
