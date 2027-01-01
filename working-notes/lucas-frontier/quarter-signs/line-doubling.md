# Unlimited exponents when both coefficients vary

[Single-index sieve](box-sieve.md) · [Support count](support-box.md) · [Checks](check_line_doubling.py)

**Proof draft.** Take $P=ax+b,\ Q=cx+d$ with $D=ad-bc\ne0$ and integer coefficients bounded by $B^A$ for fixed $A>0$. Count eligible integers $|x|\le B$ with even one failed witness at **any** index $n>30$ with $\operatorname{rad}(n)\le B^\delta$. All exponents are unrestricted.

* On every such line the count is $O_{A,\delta}(B^{1-\eta})$ for some $\eta>0$ if $0<\delta<1/48$.
* For $0<\delta<1/4$ it is at most $B^{1/2+2\delta+o(1)}$ if $ac=0$ or $J=2c^2+4aD\notin\{0,c^2,-c^2\}$. This includes $P=4(x+1),Q=x$ where $J=-62$, even restricting $x$ to primes since the exceptional count is $o(B/\log B)$.

The estimates are uniform in the line. A prescribed parameter could remain exceptional forever. The two project height bounds enter only to count possible indices.

## 1. Two signs

Write $R=\operatorname{rad}(n), w=n/R$. At failure $C_n=e y^2$ for some signed divisor $e$ of $R$. Over an odd prime field of size $l$ with $l\nmid R$, use split root ratios $t\ne0,\pm1$. Then
$$
 W(t)=\chi(e\Phi_R(t^w))=-1
$$
rules out this twist for every parameter giving this ratio, by evenness of $\varphi(n)$. Here $\chi$ is the quadratic character extended by zero. For $ac=0$ use the coordinate-line proof directly since the affine parameter is bijective modulo primes missing its nonzero slope.

Suppose $ac\ne0$. Exclude primes dividing $acD$. The equation $(ax+b)^2=\lambda(cx+d)$ with $\lambda=(t+1)^2/t$ has discriminant $\lambda(c^2\lambda+4aD)$, a square factor times
$$
                   F(t)=c^2(t^2+1)+Jt.
$$
Thus $H(t)=\chi(F(t))=1$ suffices for solubility. The determinant excludes simultaneous vanishing of $P,Q$, and $P/(1+t)$ gives the second root. Each parameter accounts for at most two ratios. We seek $\gg l$ ratios with $H=1,W=-1$.

Take $g=\gcd(w,l-1)$. We arrange $gR/\sqrt l$ sufficiently small. Replacing $w$ by $g$ **only in the marginal distribution** of $W$ and applying Weil to the squarefree polynomial gives
$$
             |\textstyle\sum_{t\ne0} W(t)|\le gR\sqrt l+1,
             \qquad \#\{W=0\}\le gR.
$$
If $F$ has a repeated root, $H=1$ except there and we are done. Otherwise $H$ also has sum $O(\sqrt l)$ and at most two zeros. Thus $\gg l$ disagreements with an absolute constant imply $\gg l$ inputs with the desired orientation for sufficiently small $gR/\sqrt l$. The opposite mismatch counts differ by at most $(|\sum W|+|\sum H|)/2+O(gR+2)$.

## 2. Doubling

Let $w$ be odd. Put $S$ equal to the odd part of $R$, and $\epsilon=1$ for odd $R$, $-1$ otherwise. Here $S>1$ since $n>30$. Replacing $t$ by $\epsilon t$ gives $W_0(t)=\chi(e\Phi_S(t^w)), H_0(t)=\chi(F(\epsilon t))$. For odd $S>1$ the identity $\Phi_S(X)\Phi_S(-X)=\Phi_S(X^2)$ gives
$$
           W_0(t)W_0(-t)W_0(t^2)=\chi(e)
$$
away from zeros. If $F(\epsilon t)$ has distinct roots $r,r^{-1}$ then
$$
                 F(\epsilon t)F(-\epsilon t)F(\epsilon t^2)
$$
is nonsquare over the algebraic closure unless $\{r^2,r^{-2}\}=\{r,r^{-1}\}$ as multisets. Indeed compare the two quadratic factors in $t^2$ up to constants, all their roots being nonzero. Equality requires $r^3=1$, hence $\epsilon J=c^2$ modulo $l$.

Away from that case Weil for degree six gives $l/2+O(\sqrt l)$ inputs where the corresponding product of $H_0$ signs is $-\chi(e)$. Discarding zeros of the three $W_0$ factors costs at most $4gR$. Each mismatch can be used at most four times by $t,-t,t^2$.

For even $w$, $W(-t)=W(t)$. The polynomial $F(-t)F(t)$ is nonsquare unless $J=0\bmod l$ since the two simple root sets would have to coincide. The same argument now takes only two evaluations. More generally if $\zeta\in\mathbb F_l^\times$ has order greater than two dividing $w$, then $W(\zeta t)=W(t)$ and $F(\zeta t)F(t)$ is nonsquare. Multiplication by $\zeta$ cannot permute a two-element set of nonzero roots.

For the stronger range use the primes in $[\sqrt B/2,\sqrt B]$ of [the single-index sieve §4](box-sieve.md). For any fixed small $\rho>0$ all but a vanishing fraction have $g\le B^\rho$ uniformly in $w$. The nonzero integers $acD,J,J\pm c^2$ cost only $O_A(1)$ primes. Taking $\rho<1/4-\delta$ proves the requisite degree bound. Even on excluded lines, $w=1,2$ are covered by the direct polynomial argument of [§6 there](box-sieve.md) since $n\le2B^\delta$.

## 3. A slower uniform argument including the three special shapes

For $w>2$ choose $q$ an odd prime divisor of $w$ if possible, otherwise put $q=4$. Take $4\delta<\kappa<1/12$. Choose a modulus $m$ consisting of the odd part of $R$, one further factor $q$ if $q$ is odd, and a power of two at least 8, with $B^\kappa\le m<2B^\kappa$. This is possible since the odd part required is at most $R^2$. Use these reduced residues for $l$ modulo $m$.

* For odd $q$, require $l\equiv1+q\bmod q^2$ and $l\equiv3\bmod4$.
* For $q=4$, require $l\equiv5\bmod8$.
* At every other odd prime $s\mid R$ exclude $0,1\bmod s$.

There are $\gg(m/q)\prod_{s\mid R,\ s\ \mathrm{odd\ prime}}(1-2/s)\ge B^{\kappa-\delta-o(1)}$ such classes by CRT and $\omega(R)=o(\log B)$. In each take one prime $l\ll m^6$ by Linnik's theorem (the exponent 5.5 in D. R. Heath-Brown, *Zero-free regions for Dirichlet L-functions, and the least prime in an arithmetic progression*, Proc. LMS 64 (1992), suffices). They are distinct, all below $\sqrt B$ for sufficiently large $B$, with $q\mid g$ and $g\le2q$.

For sufficiently large absolute $K$ discard $l\le K(qR)^2$. Since all primes used are $1\bmod q$, this costs $O_K(qR^2+1)=O_K(B^{3\delta})$ primes, negligible by choice of $\kappa$. Removing divisors of $acD$ costs $O_A(\log B)$ more. Now $gR/\sqrt l\le2/\sqrt K$, so the last invariance test of §2 applies, including when $F$ is even. This uses only one prime per progression.

## 4. Sum over indices

With $L$ usable primes $\le\sqrt B$, the additive large sieve of [§4](box-sieve.md) bounds the surviving parameters by $O(B/L)$ for each fixed $n,e$. The twists cost $B^{o(1)}$. The coefficients are at most $2B^{A+1}$, so replacing the height bound's log box size by $O_A(\log B)$ in [the support count](support-box.md) gives at most $B^{2\delta+o(1)}$ possible failed indices across all parameters. Returning primes and prime powers use the trace bound, and the other cases have $\log n=O_A(\log B)$ by the height gap. This gives the stronger estimate with $L\gg\sqrt B/\log B$, and $B^{1-\kappa+3\delta+o(1)}$ in the slower argument. Both save a power.
