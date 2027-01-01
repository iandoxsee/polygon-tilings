# A proposed effective tail for all Lucas pairs

> **Original draft.** See the [combined review](effective-review.md) for the checked conditional result, revised parameters and remaining hypotheses. Use the [two boxes and localized masks](audit-transport.md) in place of the original single pad and use the revised digit lengths in the review.

**Proof draft for independent review.** This is a proposed explicit bound, with a new argument extending the one-target construction to algebraic inputs. The [earlier Lean theorem](one-constant.md) gives an unspecified bound. The argument here relies on additional mathematics, especially the [simultaneous transport in §4](effective-transport.md). The full argument has not been verified in Lean. The large constants are chosen to isolate the quantifiers.

## 1. Statement and reduction

Write
$$
 s=2^{10^8},\qquad b=2^{s^{301}},\qquad
 \chi=2^{b^{100}},\qquad N_0=2^{b^{100000}}.
$$

**Claim.** For all coprime nonzero integers $P,Q$ such that the characteristic roots $\alpha,\beta$ of $X^2-PX+Q$ have nontorsion ratio, every $n\ge N_0$ has an odd prime outside $Q(P^2-4Q)$ dividing $U_n$ exactly once and dividing no earlier positive term. Here $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$.

The cutoff is symbolic and very much larger than $10^{100}$. It has no parameter depending on the sequence. There is no computation by index and no dependence on the square-class descent.

**Split.** Let $Y=(\log n)/10^8$. Put one copy of each prime divisor of $n$ at most $Y$ into $m$ and set $l=n/m$. Let $\mathcal P$ consist of primes dividing $l$ but not $m$. Then
$$
 m\le n^{1/10^6},\qquad l\ge n^{0.999999},
 \qquad \sum_{p\in\mathcal P}1/p\le 1/100 .
$$
Indeed the log of the product of primes through $Y$ is at most $4Y$, by rounding up to a power of two and multiplying the bounds $\prod_{j<p\le2j}p\le\binom{2j}{j}\le4^j$ at dyadic $j$. There are at most $\log n/\log Y$ remaining primes, and $\log Y>10^{10}$.

Put $K=\mathbb Q(\alpha,\zeta)$ for a primitive $m$th root $\zeta$, $d=[K:\mathbb Q]\le2m$, $h=\log\max(|\alpha|,|\beta|)\ge1/3$, and $H=lh$. The height lower bound follows from $|Q|\ge2$ or the quadratic formula at $|Q|=1$. Consider the integral triple
$$
 a_0=\alpha^l,\qquad a_1=-\zeta\beta^l,\qquad a_2=a_0+a_1.
$$
The three nonzero entries are pairwise relatively prime as ideals, since a common prime of the roots would divide $P,Q$. In every embedding the larger of the first two absolute values is $e^H$. Thus all three are at most $2e^H$.

Let $R$ be the sum of $\log N\mathfrak p/d$ over primes of $K$ dividing at least one entry. Under failure of the claim,
$$
 2R\le (l+\sum_{p\in\mathcal P} l/p+4)h
     +(1+|\mathcal P|)\log 2+\log m,\qquad R<0.52H. \tag{1}
$$
Here is a check independent of the numerical height argument. The first two entries cost at most $\log|Q|\le2h$. Twice the radical of the third is bounded by its total multiplicity, at most $H+\log 2$ by the norm, plus its simple factors. Those above $m$ cost at most $\log m$. Elsewhere the reduced ratio $g=\alpha/\beta$ satisfies $g^l=\zeta$ with $\zeta$ still of order $m$. If $g$ has order $n$, its rational prime is prime to $n$, misses the discriminant, and first occurs at $n$. It is odd since the ratio lies in a residue field of degree at most two over the prime field before adjoining $\zeta$. The other factors in $(\alpha^l)^m-(\beta^l)^m$ are units at this prime ideal, so simple ideal valuation forces rational valuation one in $U_n$. If instead the order is smaller, it divides $n/p$ for some $p\in\mathcal P$, because the full prime powers over $m$ are forced. Then $g^{l/p}=\zeta^{p^{-1}\bmod m}$, with exponent zero allowed when $m=1$. Each such factor costs at most $(l/p)h+\log 2$ by its norm. Finally $2^{|\mathcal P|}\le n$. This proves (1). See also the [formal local argument](Discard.lean).

### The proposed effective height inequality

Here is the reusable part of the argument. Take a number field $K$ of degree $d$ with a nonzero integral generator $\theta$ of log house at most $h+3\log(2d)+2$, $h\ge0$. House is the maximum absolute value of all conjugates. Take any nonzero coprime integral triple $a_0+a_1=a_2$ with $\max(|a_0|_v,|a_1|_v)=e^H$ at every embedding. For the radical above, the proposed implication is
$$
 \boxed{\quad \log H\ge1000b^{10000},\qquad
 b^{1000}(2d)^{100}(1+h+\log H)< H/\chi^{100}
 \quad\Longrightarrow\quad R>0.90H.\quad}
$$
This is the part that needs review. The Lucas application only needs $R>0.52H$. In particular we do not have to optimize the height loss. In [§6](#6-extension-to-unequal-archimedean-maxima) we explain how the same argument would handle unequal maxima.

We use [OpenAI's Lean sources](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory), pinned at the linked revision. Below **A** refers to the directory [ABC](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/ABC), and **L** to [Vojta/Unbounded/LinearForms](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms). We use their finite lemmas. Their final explicit rational theorem alone does not give (1)'s converse for moving fields.

## 2. Parameters and the price obstruction

Use **A/Effective/Params** with digit count $b$ (called $k$ there), length $s$, $X=H^{1/1000}$, $q=s^3\lceil H^3/s^3\rceil$, $T=b^6q/s^3$. In particular $H^3\le q\le H^4$, $b\ge\exp(s^{300})$ and $X\ge\exp(b^{10000})$. Set
$$
 \epsilon=10^{-4},\quad E=30000,\quad \rho=s^{-3},\quad
 J=\lfloor\rho T\rfloor,\quad Z=H/b,\qquad
 F=1+h+\log H .
$$
For the general height statement the first inequality below is a hypothesis, and the second follows from the lower bound on $\log H$. For Lucas triples the following loose inequalities explain the room for variable fields and for arbitrarily large coefficients.
$$
 b^{1000}(2d)^{100}F < H/\chi^{100},\qquad X^{999}<H/\chi^{100}.
 \tag{2}
$$
For the first in the Lucas case use $d\le2n^{10^{-6}}$, $H\ge n^{0.99}$ and $F/H\le4/l+2/\sqrt H$ using $1/h\le3$. In both comparisons use $\log n\ge(\log 2)b^{100000}$. In particular costs linear in $h$ fit easily even when $h$ exceeds every fixed power of $n$.

We use the following version of the one-target obstruction. Labels consist of a target $*$ of price height $TH$ and one replacement of height $TH/\chi$ at **each** prime $H^{50}\le\ell\le H^{100}$. This lies above the original replacement floor $TX^{995}$ and below $TH/\mathrm{separation}$ since
$\mathrm{separation}=1+64s\lceil\exp(100b^6s^{200})\rceil<\chi$.

* Take three probe matrices per label over $\mathcal O_K$, with separate row blocks, log row and column counts at most $X^5$, and log row/column ratio at most $b^6$. Bound every log archimedean entry size by three times the price height. The normalized sum of the placewise minimum of the three log matrix sup norms at the target is at most $-TH/s$. Replacements agree with the target modulo $\ell\mathcal O_K$.
* Give at most $b^3$ integral label coordinates in $\mathcal O_K$, with target log house at most $2Z$, replacement log house at most $b^{30}(2d)^{15}F$, and congruence modulo $\ell^s\mathcal O_K$.
* At arbitrarily large split primes $p$, reduce coordinates into $W_s(\mathbb F_p)$ and matrices by the base slot. Require **A/Certificate.HasCert** for each label against the whole family with weighted degree $s^2Tp^{s-1}$ and radius $\rho Tp^{s-1}$.

For our $K$ and parameters, **these data cannot coexist**, by the [transport proof](effective-transport.md). The price argument permits varying the helper heights because it uses the lower bound for tallness, the upper bound for separation, and the unchanged target height for the prime count. The distinction matters when $h$ is large. The remaining sections construct the forbidden data under the assumption $R\le0.90H$.

## 3. Integral factors with prescribed archimedean sizes

Use normalized log ideal norm $w(I)=\log N(I)/d$ and average archimedean quantities over all embeddings, counting a conjugate pair twice. Put $H_0=H+1$. Factor
$$
 (a_i)=\prod_{e=1}^E I_{ie}^e,\qquad w_{ie}=w(I_{ie}),\qquad
 M_i=\sum_e e w_{ie}=\operatorname{avg}_v\log|a_i|_v .
$$
For valuation $t$, put $\lfloor t/E\rfloor$ copies in $I_{iE}$ and one in the remainder group if the remainder is nonzero. Thus $\sum_{ie}w_{ie}\le R+\sum_i M_i/E$. Write
$$
 \lambda_{ie,v}=w_{ie}+
 [e=E](\log |a_i|_v-M_i)/E,\qquad
 B_{ie}=w_{ie}+[e=E](H_0-M_i)/E .
$$
The average of $\lambda$ is $w_{ie}$, $\lambda\le B$, and $\sum_e e B_{ie}=H_0$. This allocates any archimedean shortfall to the high power, including at places where a unit is exceptionally small.

Here and below one may take $L=100(2d)^4 F$. For the Lucas application choose a primitive integral generator $\theta=\alpha+t\zeta$ with $1\le t\le d^2+2$, avoiding zero and collisions of embeddings. Each pair excludes at most one $t$. Its log house is at most $h+3\log(2d)+2$. For the general statement use the given generator. The order discriminant is bounded by the product of squared conjugate differences, so $\log|\mathrm{Disc}(K)|\le L/4$. The powers through $d-1$ are an integral rational basis of log house at most $L/4$, without any assertion that they span the full ring over the integers.

For each $I=I_{ie}$ take $u\in I^{-1}\setminus\{0\}$ with
$\log |u|_v\le-\lambda_{ie,v}+L$ for every $v$. Minkowski's convex body theorem on $I^{-1}$ gives this using intervals and complex discs of the indicated radii, since their volume divided by the covolume is at least $2^d$ by the average formula. Since $(u)I$ is integral, the sum of the errors $\log |u|_v+\lambda_{ie,v}$ is nonnegative, so each error is at least $-dL$. Let $r=N((u)I)$, a positive integer of log at most $dL$. Then $g_{ie}=r/u$ belongs to $I$, and
$$
 \lambda_{ie,v}-L\le\log |g_{ie}|_v\le\lambda_{ie,v}+2dL.
$$
Write $D_i=\prod_e r_{ie}^e$ and $D=\prod_i D_i$. The residual $a_i\prod_e u_{ie}^e$ is integral of log house at most $E^2 L$ by the weighted sum of the $\lambda$'s. Multiply $g_{i1}$ by this residual and by $D/D_i$. We now have
$$
 \prod_e g_{ie}^e=D a_i,\quad
 \log|g_{ie}|_v\le B_{ie}+U-[e=E](H_0-\log|a_i|_v)/E,
 \quad U=10E^2dL.
$$
Also $\log D\le U$ and $g_{ie}\in I_{ie}$ still holds. Below $U\ll Z$ is used only via (2).

### Digit coordinates

Every algebraic integer of log house at most $B_{ie}+U$ has an expansion in base $R_0=\lceil e^Z\rceil$ with
$n_{ie}=\lfloor B_{ie}/Z\rfloor+3$ digits of log house at most $Z+2L+3$. For one division, round the coordinates of the integer divided by $R_0$ in the power basis to nearest integers, using the real Minkowski vector space. The error has house at most $d e^{L/4}$, so the remainder belongs to $\mathcal O_K$ and has house at most $R_0d e^{L/4}$. Repeating $n_{ie}-1$ times leaves a quotient of house at most $e^{B_{ie}+U}/R_0^{n_{ie}-1}+2d e^{L/4}$.

Use an independent variable for each digit and one for the common base. The integer polynomial $G_{ie}$ summing digit times base power has degree at most $n_{ie}$. Take the common degree budget $K_0=b+4E^2+2$ in **A/Rational/Form**, since $\sum_e e n_{ie}\le K_0$. There are at most $1+3K_0<b^3$ variables. Denote the target vector by $z_*$. At this vector the three products satisfy the exact addition relation.

### Replacements even at primes dividing the clearing factor

At $\ell$ choose small lifts of the coordinates modulo $D\ell^s\mathcal O_K$, using the same rounding procedure. The lifts have log house at most $U+100s\log H+2L+3$. Adding the modulus to a constant digit if necessary makes all factors nonzero. Let $A,B,C$ be the new three products. Thus $\delta=A+B-C$ is divisible by $D\ell^s$.

As $(a_0,a_1)=1$, take $u,v$ with $ua_0+va_1=1$ and replace them by small representatives modulo $\ell^s$. The multipliers
$$
 (t_0,t_1,t_2)=D^{-1}\big((uA+vB)(1,1,1)-\delta(u,v,0)\big)
$$
are integral and congruent to one modulo $\ell^s$. They satisfy $t_0 A+t_1 B=t_2 C$. Multiplying the exponent-one digits of the three blocks by these respective multipliers produces $z_\ell$. The multipliers are nonzero by their congruences, so the three products stay nonzero. The product heights before adjustment are bounded by $K_0(U+100s\log H+2L+10+\log(2K_0))$, and the multiplier heights by this plus $100s\log H+2L+10$. This gives the stated helper coordinate bound.

## 4. Probes and savings

Use the matrices **A/Rational/Form.S**, evaluated over $\mathcal O_K$. In detail take
$$
 r_e=\max(0,\lfloor T((e-1)/2-2\epsilon e)\rfloor-2J),\qquad
 H_i^{\rm pol}=\prod_e G_{ie}^{r_e}.
$$
Use the row degrees of that source, namely
$L_i=\lceil\mu_i T-\sum r_e n_{ie}\rceil+T$, where $\mu_1=\mu_2=K_0$ and
$\mu_0=K_0-(K_0-\sum e n_{0e})(1/2-\epsilon)$.
Since $r_e\le Te/2$ and $\mu_i\ge K_0/2$, the ceiling has a nonnegative argument and $L_i+\sum r_en_{ie}\le (K_0+2)T$. Rows on block $i$ are the Taylor coefficients of $H_i^{\rm pol}$ times each monomial through degree $L_i$, expanded at the label. Columns are indexed by increment monomials through degree $J$. All other rows are zero. Congruence follows by integral evaluation. With $f\le b^3$ variables, the row/column count ratio is at most $3((K_0+2)T/J+1)^f$ by the binomial formula. Its log is below $b^6$. Log dimensions are at most $\log 3+f\log((K_0+2)T+f+1)<X^5$.

For log house $W$ of the coordinates (increased to zero if negative), all entries have log house at most
$$
 (K_0+2)T(W+\log(2K_0)+2)
$$
by the coefficient sum norm and translation. This is below $3TH/\chi$ for the replacements by (2).

For the target at an embedding $v$, let $\delta_{iv}=H_0-\log|a_i|_v\ge0$. In every Taylor contribution at least $(r_E-J)_+$ copies of $G_{iE}$ are evaluated without differentiation. This removes at least $0.49 T\delta_{iv}$ from the preceding bound with $W=Z+2L+3$. Indeed their individual log size is at most $B_{iE}+U-\delta_{iv}/E\le n_{iE}Z-\delta_{iv}/E$ and $(r_E-J)_+\ge0.49 ET$. To justify the same estimate after summation, expand each factor separately, using the coefficient sum norm at unit increment for the positive-degree part and for the monomial. Every contributing choice has the indicated number of constant factors. Replacing their majorants by the improved ones saves the common exponential factor before summing. Consequently the log sup of block $i$ is at most
$$
 T(1.001 H-0.49\delta_{iv}).
$$
At least two entries have log absolute value $\ge H-\log2$ by the sum relation and the fixed maximum of the two root powers. Hence the average of the **minimum** of the three log sups is at most
$T(1.002H-0.49(3H_0-\sum_i M_i))$, since the largest deficit differs from the sum by at most four.

At a finite place select the block of the original entry divisible there, if any. The ideals of the original entries are coprime. Each block retains $I_{ie}^{(r_e-J)_+}$ in every Taylor coefficient. The total saving divided by $T$ is at least
$$
 \sum_{ie}((1/2-3\epsilon)e-1/2)w_{ie}
 \ge 0.499\sum_i M_i-R/2
$$
by the floor bound $3J+1\le\epsilon T$ and the grouping estimate. Thus the normalized placewise minimum divided by $T$ is at most
$$
 1.002H-0.49(3H_0-\sum_i M_i)-0.499\sum_i M_i+R/2
 \le -0.018H<-H/60<-H/s .
$$
For the Lucas failure bound $0.52H$, the same calculation yields $-0.208H$. This uses no lower bound for any individual conjugate and no estimate for a linear form in logarithms.

## 5. Certificates in the prime field

Take arbitrarily large primes splitting completely in the normal closure of $K$, avoiding the norms of every nonzero product at the finitely many labels. This only requires infinitude, by Chebotarev. Reduction at a chosen place gives a map to $\mathbb Z/p^s\mathbb Z=W_s(\mathbb F_p)$. Lift every reduced coordinate to an integer. The products $A,B,C$ of each label now satisfy $A+B=C$ modulo $p^s$, with all entries units there. Use the same multiplier formula with denominator one and $uA+vB\equiv1\bmod p^s$. This makes the relation exact over the integers without changing any coordinate modulo $p^s$.

Apply [MovingLabels.lean](MovingLabels.lean), which adapts **A/Effective/Rational/Certificates.certificates** to this quantifier order. Use **A/Rational/Base.Param** with $k=b$. We have $\epsilon\log s>40$, $b\ge s^{10}$ and $T\ge\max(s^6+2,b^3)$. Its line nonvanishing threshold depends on $\epsilon,s,T$ alone. The other prime requirements are $p>E$ and nonvanishing of the three entries modulo $p$ at every label. In particular there is no dependence on the size of these newly chosen lifts. The Witt centers agree, and the Taylor matrices have the prescribed reductions since the digit forms have integer coefficients. The certificate degree and radius are precisely those in §2. This supplies the last input to the [one-target contradiction](effective-transport.md).

## 6. Extension to unequal archimedean maxima

This extension is optional for Lucas pairs. For an arbitrary coprime integral triple in the height statement, put $H_v=\log\max(|a_0|_v,|a_1|_v)$ and $H=\operatorname{avg}_v H_v$. Keep the same two quantitative hypotheses. The following changes give the proposed inequality for this average.

* Use $\gamma_{iv}=\log|a_i|_v+H-H_v$ in place of $\log|a_i|_v$ in the definitions of $\lambda$ and $\delta$. The averages $M_i$ are unchanged. The maximum of $\gamma_{0v},\gamma_{1v}$ is $H$ and the third is at most $H+\log 2$. Thus the argument with the largest deficit is unchanged.
* By the same Minkowski argument on $\mathcal O_K$, there is a common $c\ne0$ integral with $\log|c|_v\le H-H_v+L$. The average of $H-H_v$ is zero, so $C_0=|N_{K/\mathbb Q}(c)|$ has $\log C_0\le dL$. In the residual use $ca_i\prod_e u_{ie}^e$. Its log house is at most $(1+\sum_{e=1}^E e)L\le E^2L$ by cancellation of $\gamma_{iv}$. The three products now equal $Dca_i$. All original ideals $I_{ie}$ are retained.
* For the replacement construction only, use $D'=DC_0$ instead of $D$ in the lifting modulus and the multiplier denominator. Take small representatives modulo $C_0\ell^s$ of solutions to $ua_0+va_1=C_0/c$, which exist by coprimality and integrality of $C_0/c$. This precision gives $uA+vB\equiv D'\pmod{D'\ell^s}$ after lifting. The new log costs grow by at most $dL$ in the lift and in the representatives, within the stated helper bound. The multiplier formula then works verbatim. This avoids any archimedean estimate on $1/c$.

Taking $c=1$ works throughout for the original Lucas triples.

**Review boundary.** This proof uses the effective one-target price argument and horizontal packets together. The comparison between integer and algebraic transports in the companion note is the principal new proof obligation. The result should be treated as a candidate theorem pending independent review, especially of the simultaneous congruences, height costs and rank errors. No numerical value for the unrestricted varying-field abc constant is asserted.
