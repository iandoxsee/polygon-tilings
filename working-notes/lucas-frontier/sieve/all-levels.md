# Removing the dimension loss from lower levels

**Proof draft for independent review.** Ian Doxsee used Astra 6.3 extensively. This argument concerns the binary sign test of [Common quarter](common-quarter.md). Its application to Lucas sequences uses that separate written argument.

On $G_m=(\mathbb Z/m)^\times/\{\pm1\}$, $m$ odd and greater than one, let $B_m$ be the binary span of
$$
 L_m(x,u)(j)=\lfloor xuj/m\rfloor-\lfloor xj/m\rfloor\pmod2
$$
for all $x\ne0\bmod m$ and all positive odd units $u$. Write $A_m$ for the span with $x$ restricted to units. Put $N=|G_m|$, $\delta_t f(j)=f(tj)+f(j)$ and
$$
 D=\delta_2^2\prod_{\ell\in S}\delta_\ell=\delta_4\prod_{\ell\in S}\delta_\ell,
$$
where $S$ is any set of odd primes not dividing $m$.

**Claim.** If the common quarter test vanishes identically at $m$, then
$$
 DB_m\subseteq B_m^\perp,
 \qquad 2\dim B_m\le N+\dim\ker D
 \le N\left(1+\frac1{\operatorname{ord}_{G_m}(4)}+
              \sum_{\ell\in S}\frac1{\operatorname{ord}_{G_m}(\ell)}\right).
$$
The kernel is taken on the whole sign space. For fixed $S$ this gives $\dim B_m\le N(1/2+O_S(1/\log m))$ since $t^k\equiv\pm1\bmod m$ implies $t^k\ge m-1$. There is no error term for passing from $A_m$ to $B_m$.

## 1. At the top level

Write $Q_m(j)=[\cos(2\pi j/m)<0]$. The test says $\delta_2\prod_{\ell\in S}\delta_\ell Q_m$ is orthogonal to $B_m$. Indeed inverses of differences differ from the forward operators by translations, and the sign span is translation invariant. By the sine double angle formula
$$
 \delta_2 L_m(x,u)(j)=Q_m(uxj/2)+Q_m(xj/2)
$$
where division by two is modulo $m$. To see this, lift $x$ to an even integer and compare the signs of the two cosine factors. Thus $DA_m\perp B_m$.

## 2. Lower levels on both sides

Take two generating rows of $B_m$, with respective exact levels $a=m/(x,m)$ and $b=m/(y,m)$. They are inflated rows from $A_a,A_b$ since the input at each reduced level is a unit. Write $d=(a,b)$ and $c=\operatorname{lcm}(a,b)$.

If a prime of $m$ is missing from $c$, every fiber over $G_c$ has even size, so the pairing after applying $D$ to the first row is zero. If $d=1$, the map $G_c\to G_a\times G_b$ has fibers of size two, and again the pairing is zero.

Otherwise $d>1$ and $c$ contains every prime of $m$. The reduction $G_m\to G_c$ has odd fiber size and
$$
                G_c\simeq G_a\times_{G_d}G_b .
$$
Indeed two classes agreeing up to sign modulo $d$ have a unique compatible choice of signs up to common negation, since $d$ is odd and exceeds one. Use CRT. Consequently the pairing on $G_m$ is exactly the pairing on $G_d$ of the two fiber sums from $G_a$ and $G_b$.

Summing a top row from a level $a$ down to $d$ gives a top row at $d$ acted on by
$$
               \prod_{p\mid a,\ p\nmid d}\delta_{p^{-1}}.
$$
Here and below the products run over primes. To check a single step from $p t$ to $t$, sum the sine signs over the $p$ lifts of each label. Their product before taking signs is $E_t(x,u)$ by the product of the binomials over $p$th roots and oddness of $p$. If $p\nmid t$, delete the nonunit lift with value $E_t(p^{-1}x,u)$. If $p\mid t$ all lifts are units. This gives the formula. Fiber sums commute with translations by units of the original level.

Transfer the second row's factors to the first by adjunction. Since $d=(a,b)$, the two lists of lost primes are disjoint and their union is exactly the set of primes of $m$ absent from $d$. Thus, up to an invertible translation, the operator in the pairing on $G_d$ is
$$
             D\prod_{p\mid m,\ p\nmid d}\delta_p .
$$
But the original common test, at $x=(m/d)z$, says that the common test at $d$ vanishes with exactly these extra missing primes. Indeed the upper-quarter interval folds by reflection under projection to $d$, and removing the multiples of each absent prime gives its difference by inclusion-exclusion. All units modulo $d$ lift. Now use §1 at $d$ to obtain zero. This proves the claimed orthogonality for all pairs.

Finally $\dim DB_m\ge\dim B_m-\dim\ker D$. Each factor $\delta_t$ of $D$ has kernel of dimension $N/\operatorname{ord}_{G_m}(t)$ by counting cycles. Subadditivity of nullity under composition gives the bound. If $G_m$ is cyclic, the exact nullity is the degree of the gcd of $X^N-1$ with $(1+X^{e_4})\prod_{\ell\in S}(1+X^{e_\ell})$, using exponents in any cyclic generator.

The [finite checker](check_all_levels.py) compares 178,202 direct inner products against the fiber formula and tests the exact nullity inequality at six vanishing tests. The proof is independent of these calculations.

## 3. What simultaneous failure costs

For every divisor $d>1$ of $m$, put $R_d=\{p:p\mid m,\ p\nmid d\}$ over primes. Apply the bound at $d$ with $S\cup R_d$ by projection. Using natural logarithms gives
$$
 \frac{2\dim B_d}{|G_d|}\le 1+\frac{\log(4\prod_{\ell\in S}\ell)+\log(m/d)}{\log(d-1)} .
$$
Thus failure along $m\to\infty$ for fixed coefficients requires a loss of at least $(1/2-o(1))|G_d|$ dimensions **simultaneously** at every level with $\log d/\log m\to1$. The same holds if the product of the missing primes is $m^{o(1)}$. A lower bound above half by any fixed positive proportion at even one such level would suffice. We do not have this lower bound in general.

For comparison, the [earlier single-period criterion](../interval/horizontal.md) at a prime forced a deficiency of at least $\tfrac12\log_2 m-1$. Here we exploit the quarter word in the common test and use both sides of the pairing. The new estimate concerns this specific failure, with the dependence on the sizes of the multipliers displayed above.

[HalfSignature.lean](HalfSignature.lean) checks the dimension argument for a list of linear maps under the orthogonality hypothesis. Use the same space for both inputs and zero extra loss here. The projection, cycle count and arithmetic remain written proofs.
