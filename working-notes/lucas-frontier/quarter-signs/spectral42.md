# Independent check of the two spectral comparisons

The normalization of (1) in [profile41](profile41.md) has been corrected. With the convention of Absolute (2.4), the reflected fee is $\epsilon D_+(b)/2$. The larger $\epsilon D_+(b)$ is a true upper bound, but insufficient to justify the later constant by itself. The actual numerical calculation in §3 already uses the sharper fee. With this clarification I found no counterexample to the two comparisons. They also apply down to $h=1/3$, and the real comparison extends to arbitrary squarefree labels with a stated extra cost below.

This is a paper check of the application of [Absolute](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf) and [EMW](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf), taking those preprints' results as inputs. The computation below concerns the constants. The arithmetic of the remaining indices, the upstream preprints' proofs and an end-to-end Lean verification are outside this check.

## 1. Which inequality is being used?

Use a totally imaginary finite Galois field $E$ containing the data. Put $e=[E:\mathbb Q]$, $f=[F:\mathbb Q]$, $G=\operatorname{Gal}(E/\mathbb Q)$, $H_F=\operatorname{Gal}(E/F)$. Start with Absolute **Theorem 10.2**. For $g\in H_F$ use order $b(x)$ and line $\Lambda_g=g^{-1}P_*$. For $g$ outside this subgroup use zero order. Then

* The evaluated line is always $P_*$. This is exactly the hypothesis (10.6) of the field comparison Lemma 10.3. The flag is over $F$, the mark may be outside it.
* Every product of two complex conjugations fixes $F$ pointwise for either field in profile41. Thus the orders themselves satisfy the envelope condition (10.3). There is no clipping penalty.
* A class per active $g$ comprises all the pieces for that $g$, with the same line. Their contribution is $C_{P_*}(b)$, since equality of lines is preserved by $g$. The cross terms there are nonpositive. For any conjugation $c$, edges $\{g,cg\}$ never have two active ends in the imaginary quadratic case. In the totally real case there are $e/(2f)$ active unordered edges. Each contributes the positive kernel $1/(2(x+x'))$ on the full ordered frequency square, hence $2D_+(b)$ by (2.4). Multiplication by $f/(2e)$ in (10.5) gives **one half** of $C_{P_*}(b)+\epsilon D_+(b)$, where $\epsilon=0,1$ respectively.
* The masses for stability are exactly $n_v w_v$ at flags, with $R(b)/f$ distributed over the $F$-conjugates of the mark. This follows from (10.1) **before** scaling the inequality by $f$.
* If the metric at $\iota:E\to\mathbb C$ depends only on $\iota|_F$, then $h(g^{-1}P_*)=h(P_*)$ for $g\in H_F$. Reindex $\iota$ by $\iota g^{-1}$ at infinity and permute the finite places. This suffices. Invoking Theorem 10.9 verbatim for multiple metrics would omit its common-real-metric hypothesis.

Consequently the bound on the right of the comparison for $\sum_v n_v(V_v^F-f w_v h(\alpha_v))$ is
$$
 R(b)h(P_*)+\tfrac12(C_{P_*}(b)+\epsilon D_+(b))
 +\tfrac14 R(b^2)\log|\operatorname{disc}F|/f+\tfrac12\sum_v n_v C_v^F.
$$
The last two terms follow from (10.7) and the norm of the different. These scalings matter because $C_v^F$ is a local scalar contact, distinct from the archimedean form $C_{P_*}$.

For the real comparison $K=\mathbb Q(\zeta_{30})$, $F=K^+$. The determinant of $P_0$ is a unit since up to a root of unity it is $1-\zeta_{15}$ and $\Phi_{15}(1)=1$. The discriminant of the basis $1,\zeta_{30}$ over $F$ is this unit squared, so $K/F$ is unramified at finite places. The cyclotomic discriminant gives $|\operatorname{disc} K|=3^4 5^6=1125^2$, hence $\operatorname{disc} F=1125$. Changing the lift of an embedding swaps the rows of $P_0$, thus right multiplication by its inverse changes by a unitary permutation on the output. The scaled metric of profile41 has determinant one, is real by the same swap, and satisfies the above condition. The scaling contributes zero **on average**, since the determinant is a unit. At finite places $P_0$ preserves the maximum norm. The flag $(t,1)P_0$ is over $F$ projectively because conjugation multiplies the row by $1/t$. For the mark and flags the resulting height is exactly the usual Euclidean height of $(z,1)$ and $(t,1)$ respectively.

## 2. Local first-order calculation

For one selected embedding the only slots are $(\mathrm{id},s)$. At the place of $F$ below $v$, two slots use the same component precisely when $f_p\mid s-s'$ for residue degree $f_p$. For $s>s'$ the pair fee before integration and division by two is $p^{-s}\log p/e_p$ by (6.3) and (6.17), with ramification index $e_p$. Substitution $x=p^s u$ gives $dR(x)=p^{-s}dR(u)$ and summation over $s$ covers all frequencies. Thus the local half-fee is exactly
$$
 \frac{\log p}{2 e_p}\sum_{j\ge1}\int b(x)b(x/p^{jf_p})\,dR(x).
$$
There is one component at each shift with positive order, even if $p$ splits completely. Summing over $v\mid p$ uses $\sum n_v=1$ and the same $e_p,f_p$ because both coefficient fields are Galois.

Omitting conditions at other slots enlarges each earlier kernel, so the sum of isolated pivots is a lower bound before subtracting this fee. At a single slot apply Frobenius on the Witt factor to transport its evaluation to shift zero. The parameter transports to a generator up to a unit. In the selected local component write $\xi_F$ for the parameter, $V(p)=1$ and $\partial_F t$ for the evaluated first coefficient of the algebraic lift minus the bracket of an integral chart coordinate $t$. Use the **same** bracket over the rational and coefficient frames. The unique algebraic lift maps to the relative lift, and
$$
 \partial_F t=\theta(\xi_{\mathbb Q_p}/\xi_F)\,\partial_{\mathbb Q_p}t,\qquad
 V\big(\theta(\xi_{\mathbb Q_p}/\xi_F)\big)=V(\mathfrak D_{F_v/\mathbb Q_p}).
$$
This is the generator comparison in Absolute (9.5), (10.9) or EMW (2.2), up to a harmless unit. In particular an absolute lower bound is still valid in the relative calculation. The opposite direction **loses** the different.

For clarity, in the primitive flag chart the row is $[1,t]$. Its entries after shifting have constant lifts $T_{xw/2}, \langle t\rangle T_{-xw/2}$. The one of smaller valuation $r=\min(xw/2,\nu(t)-xw/2)$ divides the other by an integral bracket ratio already in the rational Witt ring, where $\nu=V\log p$. After subtraction, division by $\xi_F$ and evaluation, the second column has valuation $\nu(\partial_F t)-r$. The first kernel column is obtained by multiplying the pivot column by $\xi_F$, contributing $r$ again. Thus the two-layer sum is $\min(2r,\nu(\partial_F t))$. As in Absolute Lemma 2.4, one first takes shifts in the value group then extends continuously. This justifies use of the isolated formulas in the relative frame.

In a small finite local field $L$ containing $t$, of absolute ramification index $e_L$, the scalar lift and bracket have Gauss valuation $V(t)$ and their difference is integrally divisible by $\xi_L$. By EMW Lemmas 2.7 and 15.12 the relative coefficient has valuation at least $\max(0,V(t)-1/e_L)$. Descending to the rational frame gives
$$
 V(\partial_{\mathbb Q_p}t)\ge
 \max\{-V(\mathfrak D_L),\,V(t)-1-v_p(e_L)\}.
$$
Here $V(\mathfrak D_L)\le 1-1/e_L+v_p(e_L)$ by differentiating an Eisenstein polynomial over the maximal unramified subfield. Nonzero derivative terms have distinct fractional parts of their valuations, so the leading term gives an upper bound. No bound on the ramification of the global Galois closure is needed. For negative first-coefficient lower bounds we may change integral lifts, add, multiply and invert units by EMW Lemma 15.12. Coefficients unramified over the local coefficient field have integral relative lifts.

## 3. Real comparison with arbitrary squarefree labels

Suppose $n>30$ is squarefree, $m\mid n$, $k=n/m\ge30$. Set $X=a^k/\zeta_m$, $z^{30}=X$, $m'=m/\gcd(m,30)$. For an individual primitive label let $C$ be the weighted repeated primitive mass in profile41. Then the proposed bound extends to
$$
 C\le 0.6761kh+10.15(h+5.5+\log m').
$$

At a primitive place $p\ge n-1$ with $X\equiv1$, $p\nmid 30mQD$, the data are unramified and the roots of unity are separated. The contact is $v_p(U_n)\log p$ from the factorizations of $X^m-1$ and $z^{30}-1$. The contact survives changing to the primitive flag basis by the unit determinant. The first coefficient loses at most $\log p$, so retains at least half the contact for multiplicity at least two.

For inactive places use whichever of $z,z^{-1}$ is integral and pass to a chart with unit denominator. The chart coefficients from $P_0$ are unramified over $F$. Use the following disjoint accounting.

* At $p\mid Q$ the original roots lie in $\mathbb Q_p$ by Hensel. The integral orientation has valuation at least $k/30\ge1$. The field $K(\zeta_m)$ is tame because the conductor is squarefree. Adjoining $z$ has degree dividing 30 since $\mu_{30}$ is present. The absolute estimate above therefore charges at most $v_p(30)$.
* At $p\mid m'$ away from $Q$, $p\ge7$. The cyclotomic, quadratic and thirtieth-root steps are all tame, so charge at most one. The sum of these extra charges in log units is at most $\log m'$.
* Elsewhere $\zeta_m$ is unramified over $F$, including at 3 and 5, and $z$ is a unit. The bound for $a$ costs zero off $D$, at most $1/2$ at odd primes of $D$ and $3/2$ at 2 if $2\mid D$, by the quadratic different estimate. It passes to $X$. Choose the bracket of $X$ to be the thirtieth power of the bracket of $z$, giving $\partial_F X=30z^{29}\partial_F z$. This adds at most $v_p(30)$.

The discriminant cost is at most $h+\tfrac32\log2$ because $|D|\le4\exp(2h)$ and $2\mid D$ implies $4\mid D$. Thus the total inactive cost is at most $h+\tfrac32\log2+\log30+\log m'$. No extra factor $m$ occurs in the root extraction.

For stability, the determinant product formula bounds one flag's mass by $kh/30+\log 2$. A mark line has mass at most $R/2$. It differs from every flag since $X$ has infinite order. If either bound exceeds half the flag mass $C$, the claimed estimate holds immediately. Otherwise apply §1. The rational checks below give the constants by integrating the pivots.

Summing over all primitive labels on failure, each primitive prime contributes exactly once at every place above it. With the old-prime bound of [arch40 §1](arch40.md), the necessary inequality is
$$
 \varphi(n)h-B_n-\log n
 \le \varphi(m)\big(0.6761kh+10.15(h+5.5+\log m')\big).
$$
A uniform choice, with $W=2^{\omega(n)-1}$, $p_0$ the least prime of $n$ and $p_1$ the least odd prime for even $n$, is
$$
 B_n=
 \begin{cases}
 W\max(\tfrac12\log p_0,\log 2),&n\text{ odd},\\
 W\max(\tfrac12\log 2,\tfrac14\log p_1),&n\text{ even}.
 \end{cases}
$$
Indeed for $0<t<1$, pairing divisors of squarefree $N$ on its smallest prime $p$ leaves factors $(1-t^{pd})/(1-t^d)$ between 1 and $p$, with $2^{\omega(N)-2}$ denominators if composite and none if prime. For positive real ratio use $N=n$. For negative ratio use $N=2n$ if odd and $N=n/2$ if even. This avoids assuming a small second prime in extending (3).

## 4. Nonreal comparison at all heights

Use profile41's $r,w,z$ with $z^6=w$, $H=kh$ and $h=\tfrac12\log Q$. At infinity $t=|z|$ satisfies $|t^3-t^{-3}|\le2$ from $|1-w|^2=4|w|$. The excess in the Euclidean height over $h(X)/12$ is $\tfrac12\log(t+t^{-1})-\tfrac16\log2$ there. At odd places the finite excess vanishes, at 2 it is at most $\tfrac16\log2$ by inspection of $[-4w:(1-w)^2]$. This proves the $0.4$ allowance. The flag masses and mark masses in profile41 already pass stability at $H=10$, and all slopes preserve the comparison. In particular $k\ge30$, $h\ge1/3$ suffice. The two orientations over each prime of $Q$ have mass $1/2$ each by local splitting and quadratic conjugacy.

At a pole, $V(w-1)=u/2+V(2)$ with $u=k v_p(Q)$, by $w-1=-2/(r+1)$. Hensel at 1 for the sixth power gives contact $u/2-V(3)$ with some $\tau\in\mu_6$, inside the field of $r,\zeta_m,\mu_6$ for this orientation. At a zero use the axis with contact $(u-2V(2))/6$. For $p\ge5$ all extensions here are tame. With $s=1$ or $7/5$ respectively the integrated second-order loss from shifting the derivative down by $\log p$ is at most $-cs\log(1-(\log p/c)^2)$ for contact $c$ in log units. Integration over the full triangle bounds the loss even if the second layer meets only part of it. After averaging, summing and dividing by $R_2$, this costs less than $11h/k$.

At 2 the $2$-part of ramification is at most eight from $a,r,z$ and at 3 the $3$-part is at most three. Thus the maximum derivative losses in units of $\log p$ are four and two. In the pole orientation the bounds improve to two and one, since $a$ is rational locally and the sixth root near 1 is obtained without field extension. This pays for the zero contact reduction at 2 and the pole contact reduction at 3 since $V_0/(3R_2)<1$ and $U/R_2<1$. Average the two orientations before applying the budget.

Away from $6Q$, a prime of $m$ costs at most one by tameness. Over a prime of $D$ outside $m$, $a\equiv1$, so if $m>1$ the reduction of $1-X$ is nonzero and the cost is at most $1/2$. For $m=1$ the square root may add a second quadratic step giving cost at most $3/4$. Elsewhere $V(1-X)$ is integral. An odd valuation can cost $1/2$ and an even valuation costs zero, since $r\pm1$ are units and the sixth power map is étale there. The support estimate [parity40 §2](parity40.md#what-remains-of-the-odd-support-under-failure) applies even at $p\mid k$. If the residue order divides $n/q$, the auxiliary difference there is in an unramified field and has valuation at least one. This uses only $p\nmid mQD$, without any derivative of the $q$-th power map. With the constants below, (2) follows unchanged.

## 5. Reproduction

Run `python3 audit-spectral42.py`. The [script](audit-spectral42.py) independently integrates in reciprocal frequency $y=1/x$, where $dR$ becomes ordinary length and the reflected kernel becomes $1/(y+y')$. It enumerates aligned shifts by residue orders and bounds all logarithms by rational series. It checks $\gamma+\log(2\pi)>2.414$ using the harmonic lower bound and Machin's identity. Decimals in the output are for readability.

| Quantity | Bound checked |
|---|---:|
| Nonreal coefficient of $kh$ before rounding | $>0.119274$ |
| Nonreal triangle loss in units of $h/k$ | $<11$ |
| Nonreal normalized base cost | $<1.4$ |
| Nonreal total constant | $<8$ |
| Real ratio $R/Y$ | $<10.15$ |
| Real coefficient $R/(15Y)$ | $<0.6761$ |
| Real normalized cost before extra labels | $<5.5$ |
