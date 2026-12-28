# Reflecting the midpoint of a pair of primes

**Proposed theorem for independent review.** Fix any nondegenerate parameters $A,Q$ from the [Lucas and Lehmer note](lucas-density.md#1-statement) and any integer $k\ge2$. Let $1\le h\le X$ be an integer. Count the pairs of odd primes

$$
p=t-h,\qquad q=t+h,\qquad t\le X
$$

for which $|C_{pq}|$ is a $k$th power. Uniformly in $h$, we propose the upper bound

$$
O_{A,Q,k}\left(X\exp\left(-c\frac{\log X}{\log\log X}\right)\right)
$$

for some $c=c(A,Q,k)>0$. For each fixed $h>1$ we get the stronger $O_{A,Q,k,h}(X^{7/10}\log X)$. That stronger bound is also uniform in all **even** $h$.

For Pell squares take $A=4,Q=-1,k=2$. Gap two means $h=1$, so the first estimate applies. It implies convergence of the sum of reciprocals of exceptional twin **midpoints**, by dyadic summation. We do not assume that infinitely many twin primes exist, or divide by a conjectured count of twins. The estimates allow infinitely many exceptions. The [separate midpoint computation](pell-twins.md) gives an explicit lower bound for the first possible pair in the Pell case.

~~~text
t−h                  t                  t+h
 |-------------------|-------------------|
 The numerator uses (t−h)(t+h) = t²−h²

Fix t modulo the small part of a period.
Reflect t to −t modulo its large prime part.
The numerator stays fixed. The denominator can change.
~~~

This argument was developed with extensive assistance from Astra. It uses a different test from the [finite pair calculation](pell-pairs.md). We make no priority claim.

## 1. Why reflection tests a fixed gap

Write $D=A-4Q$ and $g=\alpha/\beta$ as in the [density proof](lucas-density.md). For odd primes $p<q$,

$$
C_{pq}=\frac{U^*_{pq}}{U^*_p U^*_q}.
$$

In fact the uniform first estimate also counts **all integer midpoints** $h<t\le X$ with $t-h$ odd for which the absolute value of the displayed quotient is a rational $k$th power, with $p=t-h$ and $q=t+h$ possibly composite. The quotient need not then be the primitive factor. For squares the condition is equivalent to the absolute product of the three terms being square.

Set $Y=\sqrt X$. We will select auxiliary primes $\ell$ from an interval $(Z/2,Z]$ with $\sqrt Y\le Z\le Y$ such that

$$
\ell\equiv1\bmod C,\quad C=8|AD|k,\qquad
\ell-1=sR,\quad R>Z^{3/5}\text{ prime},\quad g^s\ne1.
$$

Take $X$ large enough that $\ell\nmid2AQD$ and $C\mid s$. Use a character $\chi$ of order $k$ in $\mathbb F_\ell$. Its value at $-1$ is one. Write $g=\gamma\zeta$ with $\gamma^s=1$ and $\zeta$ of order $R$. Discard $R\mid h$, which costs at most six choices of distinct $R$ since $R>X^{0.15}$.

Fix $t\bmod s$ with the correct parity. Write $G=\gamma^t$ and $z=t\bmod R$. Ignore $z=\pm h\bmod R$ in the test, so all three sequence terms are units modulo $\ell$ by the order condition. The numerator is unchanged by replacing $z$ by $-z$ since its index is unchanged modulo $\ell-1$. In the denominator we have

$$
U^*_{t-h} U^*_{t+h}
=\frac{\beta^{2t}}{(\alpha-\beta)^2}
(g^t-g^h)(g^t-g^{-h}).
$$

The character of the prefactor is fixed since $k\mid s$. Thus if both reflected choices pass, meaning that the quotient has character one, then

$$
\chi\left(\frac{F(\zeta^z)}{F(\zeta^{-z})}\right)=1,\qquad
F(w)=(Gw-g^h)(Gw-g^{-h}).
$$

Suppose $G^2\ne1$. The two roots of $F$ are distinct and disjoint from their reciprocals. Overlap would require $G^2=1$ or $G^2=g^{\pm2h}$. The second is impossible by the $R$ component. On writing $\zeta^z=y^s$ for uniform $y\in\mathbb F_\ell^\times$, the character argument becomes

$$
\frac{y^{2s}F(y^s)}{(G-g^h y^s)(G-g^{-h} y^s)}.
$$

Replace the denominator by its $(k-1)$st power in the numerator. The polynomial has degree $O_k(s)$ and a simple nonzero root from $F(y^s)$, since $\ell\nmid s$. The multiplicative character Weil bound gives absolute mean $O_k(s/\sqrt\ell+1/R)=o(1)$, allowing arbitrary bounded values at the two ignored residues. Consequently for at least $1/4$ of the $z$ the displayed character equality fails away from the ignored residues, by taking real parts. At least $1/8$ of the $z$ fail the original test because reflection preserves uniform measure. Here we test formal residues, whether or not they correspond to prime inputs.

## 2. A useful supply of primes

We first make the condition $G^2\ne1$ hold for all $t$ outside the multiples of one specified prime $d$. Let $d$ run over primes in

$$
[L,2L],\qquad L=\varepsilon\log Y/\log\log Y
$$

with a sufficiently small fixed $\varepsilon>0$. In addition to the requirements in Section 1 require $\ell\equiv1\bmod Cd$ and that $g$ is **not** a $d$th power modulo $\ell$. Then $d\mid s$ and $d\mid\operatorname{ord}(\gamma)$, so $d\nmid t$ implies $G^2\ne1$ for large $d$.

By the [uniform auxiliary prime estimate](lucas-density.md#2-uniform-supply-of-auxiliary-primes), before imposing the power condition there are $\gg Z/(d\log Z)$ choices on each dyadic interval with $\sqrt Y\le Z\le Y$. Here $d$ is at most a fixed power of $\log Z$. We need enough choices remaining on just one such interval for each $d$.

### Bounding the primes lost to the power condition

Put $F_0=\mathbb Q(\sqrt A,\sqrt D)$, $F_d=F_0(\zeta_d)$ and $E=F_d(g^{1/d})$. For large $d$ we have $[E:\mathbb Q]\ge d(d-1)$. Indeed $g$ is not a $d$th power in $F_0$ for large $d$ by Northcott's theorem, since putative roots have bounded degree and height tending to zero and $g$ is nontorsion. The norm to $F_0$ and coprimality of $d$ and $[F_d:F_0]$ show it remains a nonpower there in $F_d$. Since $F_d$ contains the $d$th roots of unity, adjoining a $d$th root then has degree $d$.

The root discriminant of $E$ is bounded by a fixed power of $d$. For details, $F_d$ lies in the cyclotomic field of conductor $Cd$, so has root discriminant at most $Cd$. Adjoin $d$th roots of $\alpha$ and $\beta$ successively. Each step is trivial or of degree $d$. In a degree $d$ step with radicand $a$, the relative discriminant divides the ideal of $d^d a^{d-1}$ since $a$ is an algebraic integer. The root discriminant thus increases by a factor at most $d\max(1,|\operatorname{Norm}_{F_0/\mathbb Q} a|^{1/[F_0:\mathbb Q]})$. The resulting field contains $E$, giving the claim by the tower rule.

Every discarded prime in the dyadic ranges splits completely in $E$. Indeed it splits in $F_d$, avoids the ramified primes by the preceding discriminant bounds in ideal form, and $X^d-g$ has $d$ distinct roots in each residue field. Conjugates of $g$ are $g$ or $g^{-1}$. One may apply Hensel lifting locally since the two radicands are units at these primes.

For any number field $E$ of degree $n$ and absolute discriminant $D_E$, the needed weighted upper bound is

$$
\sum_{\substack{\ell\le Y\\\ell\ {\rm splits\ completely\ in}\ E}}
\frac{\log\ell}{\ell}
\ll \frac{\log Y}{n}+\frac{\log |D_E|}{n}+1 .
$$

To see this take $\sigma=1+1/\log Y$. Each such prime contributes at least $(n/e)(\log\ell)/\ell$ to $-\zeta_E'(\sigma)/\zeta_E(\sigma)$. The completed Dedekind zeta function with poles removed by $s(s-1)$ has nonnegative logarithmic derivative on the real axis at $\sigma>1$. Indeed shift its center to zero and use the Hadamard product of the resulting even entire function of order one. Pair opposite zeros, with any central zero taken separately. The exponential linear term disappears by evenness, and each summand $1/(\sigma-\rho)$ from the original zeros has nonnegative real part by $0\le\Re\rho\le1$. Differentiating the completion therefore bounds $-\zeta_E'/\zeta_E$ above by $1/(\sigma-1)+\tfrac12\log|D_E|+O(n)$ since the gamma terms are $O(n)$ here.

The discarded weight is consequently $O_{A,Q,k}(\log Y/d^2+\log d)$. The available weight before discarding is $\gg_{A,Q,k}(\log Y)/d$ by adding the dyadic intervals with endpoints $Y,Y/2,\ldots$ down to $\sqrt Y$. For sufficiently small fixed $\varepsilon$ the lost weight is less than half. Some interval therefore retains weight $\gg1/d$ and hence $\gg Z/(d\log Z)$ primes. As each $R$ occurs at most $Z^{2/5}$ times, we get

$$
J\gg Z^{3/5}/(d\log Z)
$$

tests with distinct $R$, still valid after deleting $R\mid h$.

## 3. Counting midpoints

For each of these tests define its score to be zero for $d\mid t$ or the wrong parity. On every other fixed class modulo $s$ take the indicator of a failed test, zero at the ignored residues, minus its mean over $z\bmod R$. On a desired midpoint outside $d\mid t$ the score is at most $-1/8$ even if $z$ was ignored. On the full residue system it has conditional mean zero.

Use the [interval weights](pell-box.md#combining-periods-without-taking-their-full-product) for $1\le t\le\lceil X\rceil$. Every two periods have lcm at most $Z^2\le X$. Also each $R$ is coprime to all other periods since $R>Z^{3/5}$ and every $s<Z^{2/5}$. The centered sum has second moment at most $J$, so the count outside $d\mid t$ is $O(X/J)=O(X^{0.85}(\log X)^2)$. This holds for each prime $d$ in the chosen range.

Sum those exceptional counts over $d$. The remaining midpoints are divisible by the product of all these primes, whose logarithm is $(1+o(1))L$ by the prime number theorem. Counting multiples proves the first estimate. The reciprocal sum converges because $\sum_j\exp(-c'j/\log j)$ does.

## 4. Stronger bound when a fixed prime divides the half-gap

Fix a prime $d\mid h$, now allowing $d=2$. For two distinct primes $t-h,t+h$ we automatically have $d\nmid t$. We show we can use the single interval $Z=Y$ and get $\gg Y^{3/5}/\log Y$ distinct tests with $d^2\mid\operatorname{ord}(\gamma)$. Then $G^2\ne1$ and the same second moment proves the stronger result, uniformly over $h$ divisible by this fixed $d$.

For a sufficiently large **fixed** $j$ take $K_j=\mathbb Q(\zeta_{C d^{j+1}})$ and $E_j=K_j(g^{1/d^j})$. The degrees $[E_j:K_j]$ grow without bound. To check this, set $K_\infty=\bigcup_j K_j$, $K_0'=\mathbb Q(\zeta_C)$ and $b=1+Cd$. In the abelian extension $K_\infty/K_0'$ choose $\sigma$ acting by exponent $b$ on the roots of unity of $d$-power order. This is compatible at every level since $b$ is coprime to $Cd$ and fixes the $C$th roots.

Suppose $x^{d^n}=g$ with $x\in K_\infty$. Write $\xi=\sigma x/x$ and $\eta=\tau x/x$ for any $\tau\in\operatorname{Gal}(K_\infty/K_0')$. Both are $d^n$th roots of unity. Commutativity gives $\eta^{b-1}=\tau\xi/\xi$, so $x^{b-1}/\xi\in K_0'$ is a $d^n$th root of $g^{b-1}$. By Northcott's theorem $n$ is bounded. Now if $[E_j:K_j]=d^e$, raising the chosen root to $d^e$ places it in $K_j$ since the Galois group embeds in the $d^j$th roots of unity. Thus $j-e$ is bounded, proving growth.

Among $\ell\equiv1\bmod C d^{j+1}$ the primes where $g$ is a $d^j$th power split completely in $E_j$, up to finitely many exclusions. This costs at most a limiting fraction $1/[E_j:K_j]$ by the prime ideal theorem for the fixed field $E_j$ and the prime number theorem in progressions. The positive fraction in the auxiliary prime estimate before discarding has an absolute lower bound for every fixed modulus by the same numerical margin there. Thus choose $j$ large enough first, then let $Y$ grow. For the remaining primes, $d^{j+1}\mid\ell-1$ and $g$ is not a $d^j$th power, which forces $d^2\mid\operatorname{ord}(\gamma)$. This proves the stronger bound.

## Checks and limitations

The [local test](lucas-check.py) compares the character of the reflected quotient with the direct integer recurrence for 19,044 examples. The analytic inputs include the multiplicative character Weil bound, Bombieri–Vinogradov, Brun–Titchmarsh, Northcott's theorem, the completed Dedekind zeta function and the fixed-field prime ideal theorem. No unproved hypothesis on zeros is assumed. Independent review is particularly needed for the uniformity in $h$, the count of completely split primes and the Kummer extensions in Section 4.
