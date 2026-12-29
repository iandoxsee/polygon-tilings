# Prime squares from a large cyclic field of degree a power of two

**Research draft for independent review.** Fix coprime nonzero integers $P,Q$ with $\Delta=P^2-4Q\ne0$ and nontorsion quotient of the roots of $X^2-PX+Q$. Let $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness divides $U$ for the first time at the specified positive index, has odd valuation there and avoids $\Delta$.

**Consequence for real roots.** For every sequence with $\Delta>0$, there is a set of odd primes $p$ of positive natural density among primes such that all sufficiently large such $p$ give a witness at $p^a$ and $2^b p^a$ for every $a\ge2$ and $b\ge0$. For $|Q|>1$ one can also allow any fixed finite set of additional index primes with arbitrary exponents, choosing the positive-density set of moving primes accordingly. There is **no weight-gap hypothesis on the coefficients**.

**Growing cofactor.** In §8, for $|Q|>1$ and either real roots or even $PQ$, we may take $\rho=1/1050$. There are infinitely many primes $p$ such that **every** $k p^a$ with $1\le k\le p^\rho$ and $a\ge2$ has a witness. This is a simultaneous assertion over a growing set of cofactors. The infinite set of primes in this assertion need not have positive density.

The following version includes complex roots and lets the other prime factors vary as well. Here $|Q|>1$. The case $|Q|=1$ in the real-root consequence is dealt with in §6.

**Proposed theorem.** Fix $c>0$ and write
$$
 m=\operatorname{rad}(n),\qquad t=n/m.
$$
There is a set $\mathcal P$ of positive density among primes, depending on $P,Q,c$, for which a witness exists whenever the largest prime $p$ of $n$ belongs to $\mathcal P$, is sufficiently large, and
$$
 t\ge c\varphi(m). \tag{1}
$$
For $\Delta<0$ require in addition that $PQ$ is even, $3\mid t$, or $Q$ has a prime factor other than 3. The last case can require a narrower set of moving primes, as described in §7. The constant $c$ may be arbitrarily small, fixed before choosing $\mathcal P$.

In particular for **any fixed** finite set $S$ of other primes use $c=1/\varphi(\prod_{l\in S} l)$. Then every index $p^a\prod_{l\in S}l^{b_l}$, with $a\ge2$ and arbitrary $b_l\ge0$, meets (1). The earlier height estimate required a sufficiently large ratio between height and degree. We make the degree small by splitting the polynomial into a large but fixed number of pieces.

![A four-row illustration of the weighted sign argument in §3.](aligned.svg)

## 1. A prime condition independent of the other index factors

Let $g\ge4$ be a sufficiently large fixed power of two, specified below. Choose a prime $q\mid Q$. Use primes $p\nmid 2PQ\Delta$ such that
$$
 p\equiv1\pmod{2g},\qquad
 \begin{cases}
 (q/p)=-1& q\text{ odd},\\
 2\text{ is not a fourth power modulo }p & q=2.
 \end{cases} \tag{2}
$$
The set has positive density. For odd $q$ use quadratic reciprocity and Dirichlet's theorem on primes in progressions (or the prime number theorem in progressions for natural density). For $q=2$ start with $E=\mathbb Q(\zeta_{2g})$, which contains $i$ and $\sqrt2$. Adjoining $2^{1/4}$ gives a quadratic extension since the real field $\mathbb Q(2^{1/4})$ is not Galois, so cannot be a subfield of an abelian extension. The compositum is Galois over $\mathbb Q$. The subgroup fixing $E$ has order two and its nonidentity element forms a singleton conjugacy class. Chebotarev gives a positive density of primes with that Frobenius. They split completely in $E$, and no fourth root of 2 is fixed by Frobenius.

In either case (2) alone specifies density $1/(2g)$ before the possible additional restriction in §7.

Write $J$ for the subgroup of index $g$ in $\mathbb F_p^\times$, and $L=\mathbb Q(\zeta_p)^J$. This is totally real since $-1\in J$. The prime $q$ has at most two places above it in $L$. Indeed its residue class generates the cyclic quotient of order $g$ if it is a nonsquare, and otherwise generates the subgroup of index two if it is not a fourth power. The sole finite ramification in $L/\mathbb Q$ is at $p$, which is totally ramified.

**Narrow class number.** The field $L$ has odd narrow class number. Otherwise its narrow class group has an odd, nonzero number of nontrivial quadratic characters, one fixed by the cyclic 2-group. By class field theory the associated quadratic extension $E'/L$ unramified at finite places is Galois over $\mathbb Q$. Its group is abelian, since the central kernel has order two and the quotient is cyclic. Inertia at $p$ has order $g$, and all other finite primes are unramified. The fixed field of inertia would be a quadratic extension of $\mathbb Q$ unramified at all finite primes, impossible. In particular every totally positive element with even finite valuations is a square in $L$. Indeed the ordinary class number is odd, making the square-root ideal principal, and all totally positive units are squares. For the latter fact, the narrow-to-ordinary class number ratio is a power of two and hence one. Units therefore realize all signatures, and the number of signatures equals the order of the units modulo squares by Dirichlet's unit theorem.

## 2. The square classes of the pieces

Set $k=m/p$, $d_0=\varphi(m)/g$, and use the $g$ cosets $I$ of $J$. For roots $\alpha,\beta$ in either order put
$$
 F_I(X)=\prod_{j\in I}\prod_{\xi\ \mathrm{primitive}\ k\mathrm{th}}(1-\xi\zeta_p^j X),\quad
 z=(\beta/\alpha)^t,\quad D_I=\alpha^{td_0} F_I(z).
$$
For $k=1$ take just $\xi=1$. Each $F_I$ is reciprocal of even degree $d_0$ with constant term one and coefficients in $\mathcal O_L$. Indeed its roots come in inverse pairs and the product over $\xi$ uses all primitive roots. Thus $D_I$ belongs to $\mathcal O_L$ by symmetry in the two powered roots. The product of the $F_I$ is $\Phi_m$ and the product of the $D_I$ is $C_n=\Phi_n(\alpha,\beta)$.

Suppose there is no witness. All finite valuations of **every ratio** $D_I/D_{I'}$ are even. To see this, a prime $l\mid C_n$ avoids $Q$, and the reduced root ratio has order $n/l^{v_l(n)}$ by reduction of the cyclotomic polynomial. For $l\nmid n$ this makes $l$ a first divisor outside $\Delta$ and its valuation in $C_n$ equals its valuation in $U_n$, hence is even. A prime $l\mid n$ smaller than $p$ cannot occur, since its order would be divisible by $p$ and would divide $l-1$ or $l+1$ (take $p>3$). At a prime of $L$ above $l\ne p$ at most one piece vanishes, since after extending the residue field the $p$-components of the roots of unity are distinct across cosets. Finally, all $D_I$ are conjugate in $L$ by symmetry, so at the unique prime over $p$ their valuations are identical. This cancels even a returning prime without any assertion about its valuation.

For real roots every $D_I$ is totally positive by the inverse pairing. Thus every ratio is a square in $L$. For complex roots the same conclusion follows in the stated coefficient classes by showing that the quadratic extension attached to a ratio is unramified at all finite places. Odd places have already been dealt with. At dyadic places it suffices to have a square unit modulo four, since the square root of $u\equiv1\bmod4$ gives the split or unramified algebra defined by $T^2-T-(u-1)/4$.

* If $Q$ is even, exactly one root is a unit locally. Since $t\ge2$ for large $p$, all $D_I$ reduce modulo four to the same unit, the powered unit root raised to $d_0$. This equality may be tested after extending the local field, since divisibility by four descends.
* If $Q$ is odd, put $x=\beta/\alpha$. When $P$ is even, $x\equiv-1\bmod2$ since $1+x=P/\alpha$. When $P$ is odd, $x^3\equiv1\bmod2$ by $x+x^{-1}=P^2/Q-2$. Thus if $P$ is even or $3\mid t$ we have $z\equiv1\bmod2$, giving $z+z^{-1}\equiv2\bmod4$. The Laurent polynomial $X^{-d_0/2}F_I(X)$ is integral in $X+X^{-1}$ by reciprocity. Hence $D_I\equiv Q^{td_0/2}F_I(1)\bmod4$. The elements $F_I(1)$ are totally positive units away from $p$ since their product is $\Phi_m(1)$, equal to one unless $m=p$, when it is $p$. Their ratios are totally positive units by total ramification and conjugacy, hence squares in $L$.

So in both cases the ratios are squares, by odd narrow class number. No positive sign of $C_n$ has been assumed for complex roots.

## 3. Align at one finite place

Use absolute logarithmic heights in bits as in [the exact Padé argument](normal.md). Set $K_0=\mathbb Q(\alpha)$, $K=K_0L$ and $W=h_2(\beta/\alpha)>0$. Choose the order of the roots so that at some place of $K_0$ over $q$, the numerator $\beta$ has positive valuation and $\alpha$ is a unit. This is possible by coprimality and $q\mid Q$. Its normalized weight for $\beta/\alpha$ is a fixed $w>0$. In $K$ there are at most two places above this place. Indeed if $K_0$ is quadratic then $q$ splits in it, as the characteristic polynomial has distinct roots modulo $q$, and the completion is $\mathbb Q_q$. Thus extension to $K$ has at most as many places above it as the number of places of $L$ above $q$.

For $z=(\beta/\alpha)^t$, the small places have weights
$$
 w_v=-\log_2 |z|_v/[K:\mathbb Q],\qquad \sum w_v=tW,
$$
using squared complex absolute values and finite norms raised to minus the valuation. At least one place $v_*$ has weight $\ge tw/2$. This one place is the only reason for imposing (2).

Let $f_I=\sqrt{F_I}$ be the expansion at zero taking the value one. At every small place the expansion converges at $z$ for sufficiently large $p$, since $t$ tends to infinity, the small absolute values come from the fixed base field and $4^j[X^j]f_I$ is integral. Fix one coset $I_0$. Choose $y_I\in L$ with
$$
 y_I^2=D_I/D_{I_0}=F_I(z)/F_{I_0}(z).
$$
At each small place write $y_I=s_I(v) f_I(z)/f_{I_0}(z)$ with $s_I(v)\in\{1,-1\}$. Choose each global sign so $s_I(v_*)=1$. No value in the denominators is zero by nontorsion.

On averaging over **ordered distinct** pairs of cosets,
$$
 \max_{I\ne I'}\sum_v w_v s_I(v)s_{I'}(v)
 \ge\frac{g w_{v_*}-tW}{g-1}\ge tw/4
$$
provided $g\ge4W/w$. Indeed at $v_*$ every pair agrees. At each other place the average of the products is at least $-1/(g-1)$ by squaring the sum of the signs. Choose such a pair and put
$$
 F=F_I F_{I'},\qquad Y=F_{I_0}(z)y_Iy_{I'} .
$$
We have $Y^2=F(z)$ and $Y=f_I(z)f_{I'}(z)$ on weight at least $(1/2+\delta)tW$ with $\delta=w/(8W)>0$. Crucially, the other places may split arbitrarily. Only the **actual signs** need a bias.

## 4. Applying the determinant estimate over a number field

The degree is $d=2\varphi(m)/g$. We check the two inputs for the determinant estimate.

**Odd linear coefficient at some place.** The coefficient of $X$ in $F$ is
$$
 -\mu(k)\sum_{j\in I\cup I'}\zeta_p^j
$$
since $k$ is squarefree. If it vanished at every prime of $K$ over two, its conjugates would all vanish at a fixed prime over two in $\mathbb Q(\zeta_p)$. Thus $\sum_{j\in I\cup I'}X^j$ with representatives from 1 to $p-1$ would vanish in characteristic two at every primitive $p$th root. This is impossible by degree and its zero constant term. Hence some dyadic place has valuation zero on this coefficient. The determinant lemma in [§1 of the exact Padé proof](normal.md) applies unchanged at that place with valuation normalized by $v(2)=1$. Its proof only requires integral series coefficients and the linear coefficient to be a unit there.

**Small coefficients at all infinite places.** For each fixed $g$ and any coset $I$,
$$
 \log\sup_{|X|\le1}\left|\prod_{j\in I}(1-\zeta_p^j X)\right|=O_g(\sqrt p\log p).
$$
Indeed for $p\nmid l$ the sum $\sum_{j\in I}\zeta_p^{jl}$ is $O(\sqrt p)$ by expanding the coset indicator in the $g$ multiplicative characters of the quotient and the classical Gauss sum bound. The trivial character gives $-1$ and each nontrivial sum has modulus $\sqrt p$ by orthogonality. Expand the logarithm on $|X|=1-1/p$. The terms with $p\nmid l$ cost $O(\sqrt p\log p)$ by the harmonic series with geometric damping, the multiples of $p$ cost $O(1)$. Passing to modulus one costs at most a constant factor by applying the maximum modulus principle to the reversed polynomial on the exterior, since the degree is at most $p$. Taking all $\varphi(k)$ rotations and the two cosets gives $\log\|F\|_\infty=o(d)$, uniformly in $k$ and at all embeddings as these just permute the cosets.

The proof of [the height estimate, §3](normal.md) now applies with actual sign surplus $\delta$ and height $H=tW$. For clarity, the two pairs from signed minors use coefficients in $\mathcal O_K$ after the same scaling by $4^{ab+a+b}$. At every embedding the coefficient size is at most $2^{2ab+o(d^2)}$ for $a,b=O(d)$, by the uniform estimates above. Finite integrality, the tail loss of at most $2(a+b-1)$ bits and the determinant nonvanishing all remain valid. At small places of total weight $(1/2+\delta)H$ or greater use $+Y$ for the matching branch. Thus with $a-b=d/2$, $a+b=ud+O(1)$,
$$
 H\big((a+b-1)(1/2+\delta)-a\big)\le 2ab+o(d^2).
$$
Taking $u=1/(2\delta)$ gives the convenient bound
$$
 H/d\le 1/(2\delta^2)+o(1).
$$
But $H/d=tWg/(2\varphi(m))\ge cWg/2$. Choosing $g$ a fixed power of two with
$$
 g\ge4,\qquad g\ge4W/w,\qquad cWg>1/\delta^2
$$
contradicts failure for all sufficiently large $p$. This proves the main argument whenever §2 supplies squares of ratios. It does not use the project's return theorem.

## 5. The size of the prime condition

The choice (2) is sufficient. It is often excessive. More generally the proof needs that one place carries a fixed fraction $\lambda$ of the small weight. The averaging step then gives $\delta=(g\lambda-1)/(2(g-1))$ when positive. One can insert this into the sharper optimized bound in [the one-sided estimate](normal.md). No assertion is made that all primes meet such a bound. The density is among the moving primes for a fixed sequence and fixed $c$, not among arbitrary integers.

## 6. Real units

If $|Q|=1$, take $m=p$ or $2p$. In the quadratic field $K_0$ the ratio $\beta/\alpha$ is a unit small at just one infinite place. Hence both gaps in [the reciprocal estimate](reciprocal.md) are $1/2$. Its asymptotic threshold is $1/4$. At $n=2^b p^a$, $a\ge2$, we have $t\ge p$ and $W=\log_2\max(|\alpha|,|\beta|)\ge \log_2((1+\sqrt5)/2)>1/4$. Thus $\Phi_m(z)$ cannot be square for sufficiently large $p$. The [order and return argument](return-rank.md) now gives witnesses. In detail, two cannot occur, an old $p$ necessitates rank $2^b$, which for large $p$ requires $b\ge2$ and is covered by that return theorem. Otherwise failure forces $C_n$ square and hence $\Phi_m(z)$ square. This part treats **all** sufficiently large $p$ at those indices. We do not assert the fixed-extra-primes extension here for units.

## 7. Odd coefficients and complex roots

Suppose $P,Q$ are odd and $Q$ has a prime factor $q\ne3$. Narrow (2) by requiring $3\in J$. Such primes still have positive density. Require complete splitting in $T=\mathbb Q(\zeta_{2g},3^{1/g})$ and nontrivial Frobenius in $\mathbb Q(\sqrt q)$. These conditions are compatible since $T$ is unramified at $q$ by the polynomial discriminant, whereas $q$ ramifies in the quadratic field. Both fields are Galois. Apply Chebotarev to their compositum.

We verify the missing dyadic assertion of §2. Write $R_I(X)=X^{-d_0/2}F_I(X)$. In the dyadic completions,
$$
 z+z^{-1}\equiv w+w^{-1}\pmod4
$$
for some fixed sixth root of unity $w$. Indeed $x+x^{-1}=P^2/Q-2$ is $\pm1$ modulo four, the trace of a primitive third or sixth root. The recurrence for traces yields the claim on taking $t$th powers. Since $R_I$ is a polynomial in the trace, it is enough to show that $R_I(w)/R_{I'}(w)$ is a square in $L$ and that the two values are dyadic units.

Put $d_1=(p-1)/g$ and define
$$
 G_I(X)=\prod_{j\in I}(1-\zeta_p^j X),\qquad T_I(X)=X^{-d_1/2}G_I(X).
$$
The Laurent polynomials $T_I$ are invariant under inversion. By the cyclotomic product,
$$
 R_I(w)=\prod_{e\mid k} T_{eI}(w^e)^{\mu(k/e)}. \tag{3}
$$
The phase constants agree since $\sum_{e\mid k} e\mu(k/e)=\varphi(k)$. None of the factors vanishes. At $w^e=1,-1$, ratios across cosets are squares of units by the total positivity and prime-ideal argument in §2, since the signs $(-1)^{d_1/2}$ at the negative endpoint cancel, and the products over all cosets before normalization are $p$ and 1 respectively.

For $u$ of order three, inversion and $3\in J$ give
$$
 T_I(u)^2=T_I(u)T_I(1/u)
 =\prod_{j\in I}\frac{1-\zeta_p^{3j}}{1-\zeta_p^j}=\frac{G_{3I}(1)}{G_I(1)}=1.
$$
For order six the same computation gives $T_I(u)^2=G_{3I}(-1)/G_I(-1)=1$. Thus $T_I(u)=\pm1$, independent of $I$ since $T_I$ is a polynomial over $\mathcal O_L$ in the trace variable, $u+1/u=\pm1$ is rational, and the values are conjugate. This proves the dyadic assertion by (3), so the ratio proof applies.

As an alternative, if $k$ contains a fixed prime $r>3$ with $r\in J$, one has $R_I(w)=1$ directly by pairing $e$ and $er$ in (3), since $w^{er}=w^{\pm e}$. In particular when $Q$ is a power of three, $P$ is odd and $r$ is required to divide the index, take $q=3$ in (2) and require splitting in $\mathbb Q(\zeta_{2g},r^{1/g})$ by the same argument. The general case of odd $P$, $Q$ a power of three and $3\nmid t$ is not covered by this method.

## 8. A power of the moving prime as cofactor

Take $|Q|>1$, and suppose $\Delta>0$ or $PQ$ is even. We can let the field degree grow. For every sufficiently large power of two $G$, take a prime $p$ satisfying (2) with $G$ in place of $g$, with
$$
 2G<p\le C_q G^A
$$
for an absolute $A$. We justify this least-prime bound below. Let $g$ be the largest power of two at most $\min(G,p^{1/3})$. It satisfies $g\gg_q p^{\min(1/A,1/3)}$ and condition (2) persists. In particular one obtains infinitely many distinct primes $p$.

All estimates through §4 needed for this case are uniform in these fields. Indeed the Gauss sum bound for a coset is $\le\sqrt p$ independently of $g$, by averaging the $g$ characters. The resulting logarithmic norm divided by $d$ is $O(g\log p/\sqrt p)=o(1)$ and $d\ge2(p-1)/g\to\infty$. The determinant proof and its local errors are normalized by the field degree. The quantity $\delta=w/(8W)$ stays fixed.

Take $0<\rho<\min(1/A,1/3)$. For any $1\le k\le p^\rho$ and $a\ge2$, use $n=kp^a$. In the notation of the proof the cofactor in the radical is now $\operatorname{rad}(k)$. Certainly $t\ge p$ and $\varphi(m)\le pk$. Thus
$$
 H/d\ge Wg/(2k)\longrightarrow\infty
$$
uniformly in both $k$ and $a$, a contradiction to §4.

**Least-prime input.** For odd $q$ take a nonsquare class modulo $q$ and the class 1 modulo $2G$. Apply Linnik's theorem at modulus $2Gq$. For $q=2$ the analogous argument uses the least-prime-ideal theorem for abelian extensions of a fixed number field. In detail put $F_0=\mathbb Q(i)$ and
$$
 M=F_0(2^{1/4},\zeta_{2G}).
$$
This extension of $F_0$ is abelian, being the compositum of a fixed cyclic quartic extension and a cyclotomic extension (the base contains the fourth roots of unity). Its characters have conductor norm $O(G^2)$. Indeed the latter extension has conductor dividing $2G\mathcal O_{F_0}$ by the norm description of cyclotomic Frobenius, and adjoining the fixed quartic field introduces at most a fixed conductor factor. Use the nonidentity element fixing $\mathbb Q(\zeta_{2G})$ from §1. Apply [Thorner and Zaman, Theorem 1.1 and (1.3), (1.6)](https://arxiv.org/pdf/1604.01750v2), *An explicit bound for the least prime ideal in the Chebotarev density theorem*. Take the full abelian Galois group over $F_0$ for their subgroup, so its fixed field has degree two and fixed discriminant. The maximum character conductor norm is $O(G^2)$ as just seen. Theorem 1.1 has exponents 521 and 367 on that maximum. Their definition (1.3) already requires a rational prime norm. Thus there is a degree-one prime ideal with the chosen Frobenius and norm $p\ll G^{1042}$. The prime $p$ splits in $\mathbb Q(\zeta_{2G})$ and 2 has no fourth root modulo $p$. For odd $q$, the same theorem over $\mathbb Q$ for $\mathbb Q(\zeta_{2Gq})$ gives $p\ll_q G^{521}$ in the prescribed class. We may therefore use $A=1042$ in both cases, and for example $\rho=1/1050$. This use of the bound does not imply a practical size for the primes.

[The support argument](supports.md) also shows how to use a prime other than the largest one when there is no return, and how to remove the remaining restriction on odd coefficients for sufficiently many prime factors.

## Checks

Run `python3 -B audit_aligned.py` with SymPy installed. The [diagnostic](audit_aligned.py) checks 19 exact products in cyclotomic rings, 100 individual pieces, 246 pair coefficients modulo two, 8 special trace values in §7 and 65,536 sign tables. The checks do not test prime densities or asymptotic nonexistence.

This is an asymptotic proof draft pending independent review, with no claim of priority or formal verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted in the proof and computations.
