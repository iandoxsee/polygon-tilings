---
title: "Odd multiplicity at smooth indices of Lucas and Lehmer sequences"
subtitle: "A finiteness argument with three sharp boundaries · Research draft"
author: "Ian Doxsee"
geometry: margin=0.95in
fontsize: 11pt
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. A uniform question

A prime occurring for the first time in a sequence may occur twice. In that case the new prime alone cannot obstruct a product being square. Granville [1, §7] asks whether every sufficiently late term of a nonperiodic Lucas sequence has a primitive prime divisor of odd multiplicity. We restrict the **prime factors of the index** and allow the entire sequence to vary.

Fix finite sets of primes $S,T$. Call $n$ supported on $S$ when every prime divisor of $n$ belongs to $S$. For instance $2^a3^b$ has this property for $S=\{2,3\}$ with no upper bound on the exponents. We even allow a prescribed list $T$ of primes to be ignored as potential witnesses.

**Proposed theorem.** In each row only finitely many triples of parameters and indices $n$ supported on $S$ in the indicated range lack a primitive divisor outside $T$ of odd multiplicity.

| Parameters allowed | Range by Euler's totient | In particular | Infinite failures possible at |
|---|---|---|---|
| Lucas, $\lvert Q\rvert$ a square | $\varphi(n)\ge6$ | $n>12$ | 12 |
| All Lucas | $\varphi(n)\ge8$ | $n>18$ | 18 |
| All Lehmer | $\varphi(n)\ge10$ | $n>30$ | 30 |

The last column takes $S$ containing the primes of that index and $T$ empty. It makes the three **finiteness** boundaries sharp. The theorem gives no explicit upper bound for the exceptional indices. For example it does not say that every Lucas term beyond 18 has such a divisor. It does give a single, possibly ineffective, eventual threshold depending only on $S,T$, simultaneously for all the sequences in a row. In particular, in any infinite family of distinct exceptional triples above one of the indicated boundaries the largest prime of the index must tend to infinity.

**Scope.** This proof uses classical results including Faltings' theorem. It is independent of the longer Pell and Fibonacci arguments. The primitive divisor theorem of Bilu, Hanrot and Voutier [2] ensures existence beyond 30 but does not specify parity of the exponent. Bremner and Tzanakis [3, Problem 1 and Theorem 2.1] study squares up to a factor in the entire term and use restricted index support. Here every old factor may have arbitrary valuation. At index 30 in the classical Pell sequence, for instance, the entire term is nonsquare while the cyclotomic factor is $31^2$. The method is in the tradition of finiteness via covers of curves [4]. We make no priority claim.

# 2. Conventions and the one factor that matters

For a Lucas sequence let $P,Q$ be nonzero coprime integers, take $P>0$ and set $R=P^2$. Use roots $\alpha,\beta$ with sum $P$ and product $Q$, so
$$
 U_j=\frac{\alpha^j-\beta^j}{\alpha-\beta},\qquad
 U_{j+2}=P U_{j+1}-Q U_j .
$$
For a Lehmer sequence take nonzero coprime integers $R,Q$ with $(\alpha+\beta)^2=R$ and $\alpha\beta=Q$. Use the same quotient at odd indices and denominator $\alpha^2-\beta^2$ at even indices. In both cases suppose $\alpha/\beta$ is not a root of unity. Complex roots are allowed. Count triples $(P,Q,n)$ or $(R,Q,n)$, respectively. A primitive divisor is a prime absent from earlier positive-index terms, excluding divisors of $R-4Q$ in the Lucas case and $R(R-4Q)$ in the Lehmer case.

For $n>2$ write $\zeta_n$ for a primitive $n$th root of unity and let $\Phi_n$ be homogeneous cyclotomic. Pairing opposite exponents gives
$$
 A_n=\Phi_n(\alpha,\beta)=F_n(R,Q),\qquad
 F_n(X,Y)=\prod_{a\in(\mathbb Z/n)^\times/\{\pm1\}}
 \big(X-(2+\zeta_n^a+\zeta_n^{-a})Y\big).
$$
Indeed $\alpha^2+\beta^2=R-2Q$. The polynomial has integral coefficients by Galois invariance, and its $\varphi(n)/2$ linear factors are distinct. Neither $X$ nor $Y$ occurs. The term at index $n$ is the product of the $A_d$ for $d\mid n,\ d>2$, with an additional factor $P$ for even Lucas indices.

Suppose a prime $\ell\notin S\cup T\cup\{2\}$ divides $A_n$. It cannot divide $Q$, since then $F_n(R,Q)\equiv R^{\varphi(n)/2}\not\equiv0$. Reduce the algebraic integers $\alpha,\beta$ at a prime above $\ell$. Because $\ell\nmid n$, the ratio has exact order $n$ in the residue field. This excludes $\ell\mid R(R-4Q)$ and any earlier occurrence. Its valuation in the term is exactly the one in $A_n$. Thus for an exceptional triple
$$
 v_\ell(A_n)\equiv 0\pmod2
 \qquad(\ell\notin S\cup T\cup\{2\}).
 \tag{1}
$$
No description of the possible old primes within $S$ is needed.

# 3. Why only finitely many curves occur

**Compress the index.** Put
$$
 m=\prod_{p\mid n}p^{\min(v_p(n),5)},\quad w=n/m,\quad
 R_w=(\alpha^w+\beta^w)^2 .
$$
Only finitely many $m$ occur. Either $m=n$ or $\varphi(m)\ge16$, since $\varphi(p^5)\ge16$. Also every prime of $w$ divides $m$, hence
$$
 A_n=\Phi_m(\alpha^w,\beta^w)=F_m(R_w,Q^w).
$$
The coordinates $X=R_w,Y=Q^w$ are nonzero coprime integers. Indeed the power sums of $\alpha^2,\beta^2$ satisfy an integral recurrence with sum $R-2Q$ and product $Q^2$, and $R_w\equiv R^w\bmod Q$. For Lucas sequences $X$ is a square. In the first row $Y$ is also a square up to sign.

**Separate the factors.** Fix $m$ and work in a splitting field $K$ of $F_m$. Take all its linear factors, adjoining the form $X$ for the Lucas rows and also $Y$ for the first row. This produces at least five pairwise nonproportional forms in every row. Enlarge the finite set of primes of $K$ above $S\cup T\cup\{2\}$ by the primes of the nonzero pairwise determinants. Outside that set, two forms cannot vanish simultaneously at $(X,Y)$ by coprimality. Equation (1) therefore makes the valuation of **each** value even there. The added forms have this property by construction.

For a fixed number field only finitely many square classes have this property. For example, enlarge the set again by primes generating the ideal class group. In the resulting ring of $S'$-integers the ideal of each value is the square of a principal ideal. The remaining unit has only finitely many possibilities modulo squares by the $S'$-unit theorem. The same argument works for any fixed power.

**Five forms give genus two.** Select five forms $L_0,\ldots,L_4$ and fix their square classes. Write
$$
 \frac{L_1}{L_0}=c t^2,\qquad
 \frac{L_j}{L_0}=a_j+b_j c t^2\quad(2\le j\le4),
$$
evaluated at $(X,Y)$. The first ratio determines the projective coordinate $X/Y$ uniquely. The second set of expressions follows by writing $L_j=a_j L_0+b_j L_1$. All constants are nonzero and the $a_j/b_j$ are distinct. Multiplying the last three ratios gives
$$
 D v^2=\prod_{j=2}^4(a_j+b_j c t^2)
$$
for a fixed nonzero $D\in K$. The right side is a squarefree sextic. Its smooth projective curve has genus two, so Faltings [5] gives only finitely many $t\in K$. The finite choices of classes and of $m$ therefore give only finitely many slopes $R_w/Q^w$.

**Recover the original triple.** The reduced denominator is $|Q|^w$. For $|Q|\ge2$ this bounds $w$. For $|Q|=1$ put
$$
 z=R/Q-2=\alpha/\beta+\beta/\alpha .
$$
The integer $z$ has $|z|\ge3$, since the five smaller integers give roots of unity. Choose the larger absolute value $\rho$ of the ratio and its inverse, so $\rho\ge (3+\sqrt5)/2$. Then
$$
 |R_w/Q^w-2|=\rho^w+\rho^{-w}.
$$
This bounds $w$ as well. For every fixed $w$ the map $z\mapsto R_w/Q^w-2$ is a monic degree-$w$ polynomial, by the recurrence $D_0=2,D_1=z,D_{j+2}=zD_{j+1}-D_j$. It has finite fibers. The reduced fraction $z+2=R/Q$ determines the coprime pair up to simultaneous sign. Now $n=mw$ and all original parameters have only finitely many possibilities.

# 4. Beyond squares

Fix an integer $k\ge2$. Ask instead for a primitive divisor outside $T$ whose valuation is **not divisible by $k$**. Let $r=\varphi(n)/2$, adding one in the Lucas case when $k=2$ and another when also $|Q|$ is a square. For $n>2$ the same finiteness assertion holds whenever
$$
 (k-1)(r-2)>2.
$$
Thus for cubes it suffices that $\varphi(n)\ge8$, and for any fixed $k\ge4$ that $\varphi(n)\ge6$. No optimality assertion for these thresholds is intended.

Indeed the condition still holds with $m$ replacing $n$. Use the corresponding number $r_m$ of forms and fix their classes modulo $k$th powers. The curve becomes
$$
 D v^k=\prod_{j=2}^{r_m-1}(a_j+b_j c t^k).
$$
Each of the $k(r_m-2)$ simple roots is totally ramified under projection to $t$, and infinity is unramified since the degree is a multiple of $k$. The simple roots also ensure geometric irreducibility. Riemann–Hurwitz gives genus
$$
 1+\frac{k}{2}\big((k-1)(r_m-2)-2\big)>1 .
$$
All other steps carry over unchanged. This extension does not assert existence of a prime of exponent exactly one.

# 5. Three infinite families at the boundaries

For each example it suffices that $A_n$ have even valuations away from primes dividing $n$ which cannot be primitive in that example. Throughout these examples take $Q<0$ and $R>0$, which gives distinct real roots of unequal absolute values.

**Index 12, square $|Q|$.** Take the elliptic curve
$$
 Y^2=X^3+24X^2+36X,\qquad G=(150,1980).
$$
The double has $X=(312/55)^2$, so $G$ has infinite order by Nagell–Lutz. The usual two-isogeny homomorphism sends a point to the square class of $X$ (and infinity to 1). Hence every odd multiple has $X=6z^2$ for rational $z\ne0$. Equivalently this follows by intersecting a line with the cubic, since the product of the three abscissas is a square. Write $|z|=P/H$ in lowest terms. Substitution gives $6(z^4+4z^2+1)$ square, so for $Q=-H^2$ we have
$$
 A_{12}=P^4+4P^2H^2+H^4=6a^2
$$
for an integer $a$. Neither 2 nor 3 can be primitive at 12. For distinct roots their orders divide $\ell\pm1$, and coincident roots are excluded. The infinitely many odd multiples give infinitely many ratios up to sign.

**Index 18, general Lucas.** On
$$
 Y^2=X^3-9X+9
$$
the point $(15,57)$ has infinite order, since its double has $X=1491/361$. There are infinitely many rational points arbitrarily close to it in both the real and 3-adic topologies. Indeed in the compact product of the two local groups a sequence of distinct positive multiples has a convergent subsequence. Differences give nonzero multiples approaching the identity, and translation gives the assertion. Therefore infinitely many points give $z=(X-3)/3>0$ integral at 3. At every other prime the denominator of $X$ has even valuation by the integral Weierstrass equation. Thus $z=C/P^2$ in lowest terms. With $Q=-C$ we get
$$
 A_{18}/P^6=1+6z+9z^2+3z^3=(Y/3)^2.
$$
The integer factor is square.

**Index 30, Lehmer.** Consider
$$
 y^2=256a^4+448a^3+224a^2+32a+1.
$$
It has infinitely many rational points near $(1,31)$ over the reals. Here is an explicit verification. Put $h=(y+1+16a)/a^2$ and
$$
 X=5+h/8,\qquad Y=((h^2-256)a-16h-224)/32 .
$$
Then $Y^2=X^3-X^2-13X+22$. The inverse near the point is $h=8(X-5)$, $a=(32Y+16h+224)/(h^2-256)$ and $y=ha^2-1-16a$. The image $(11,33)$ has infinite order by the nonintegral 11-adic abscissa of its double. Equivalently translate and scale to the integral short equation using $X'=9X-3$, $Y'=27Y$ and apply Nagell–Lutz. Use the same compactness argument and write $4a=R/(-Q)$ in lowest terms with $a>0$. Then $A_{30}=Q^4 y^2$ is an integer square, as claimed.

The underlying polynomial identities follow by expanding the paired cyclotomic factors. The maximal indices with totient at most $4,6,8$ are $12,18,30$. To verify these small lists it suffices to enumerate prime powers with $p^{e-1}(p-1)\le8$ and retain products satisfying the same totient bound.

# References

1. A. Granville, *Primitive prime factors in second-order linear recurrence sequences*, §7, [arXiv:1212.6306](https://arxiv.org/abs/1212.6306).
2. Y. Bilu, G. Hanrot and P. M. Voutier, *Existence of primitive divisors of Lucas and Lehmer numbers*, J. reine angew. Math. **539** (2001), 75–122, with an appendix by M. Mignotte.
3. A. Bremner and N. Tzanakis, *Lucas sequences whose $n$th term is a square or an almost square*, Acta Arith. **126** (2007), [doi:10.4064/aa126-3-4](https://doi.org/10.4064/aa126-3-4).
4. H. Darmon and A. Granville, *On the equations $z^m=F(x,y)$ and $Ax^p+By^q=Cz^r$*, Bull. London Math. Soc. **27** (1995), 513–543.
5. G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Invent. Math. **73** (1983), 349–366. Erratum, **75** (1984), 381.

The project used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematical exploration, writing and checks. This argument is offered for independent review. Its effectiveness and scope are limited as stated in §1.
