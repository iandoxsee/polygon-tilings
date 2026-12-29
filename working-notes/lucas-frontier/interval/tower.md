# An infinite family of prime levels via the subfield of degree a power of two

**Proposed theorem.** Let $4\mid P$, $Q>0$ odd, $\gcd(P,Q)=1$ and $P^2>4Q$. Write $Q=H^2 D$ for $D$ squarefree. At an odd prime $p$ put $G=\mathbb F_p^\times/\{\pm1\}$ and let $h$ be the largest power of two dividing $|G|$.

Assume

1. the order of 2 in $G$ is divisible by **four**,
2. every prime $\ell\mid D$ other than $p$ has **even** order in $G$.

Then we propose a prime away from $P^2-4Q$ first appearing to odd multiplicity at **each $n=p^a$, $a\ge1$**. There is no upper bound on the number of prime divisors of $D$. For instance at $p=17$ every nonidentity element of $G$ has even order, and 2 has order four. At larger levels the degree of the full real field can have arbitrarily large odd part. No class-number assumption on that full field is needed.

The [composite extension](composite.md) also treats additional prime divisors of the index. For $d=1$ its optimized choice of unit includes the case $D\equiv1\bmod4$, $h\ge4$, 2 of even order in $G$, and all primes of $D$ except $p$ of order divisible by four there. For example 2 has order ten modulo sign at 41. The fixed-coefficient density consequence is in §3 of that note.

## 1. Work in the smaller field

Sampling as in [the descent argument](../descent.md) reduces to level $p$, keeping the squarefree part $D$. Normalize $P>0$. Let $K=\mathbb Q(\zeta_p+\zeta_p^{-1})$, $\xi=\zeta_p+\zeta_p^{-1}$, and let $k$ be its unique subfield of degree $h$. The restriction $G\to G_0=\operatorname{Gal}(k/\mathbb Q)$ has odd kernel. Put $K'=K(\sqrt Q)$, $k'=k(\sqrt Q)$. We have $[K':k']=[K:k]$ by coprimality of the odd and (at most) quadratic degrees.

**Odd class number of $k$.** If there is a nontrivial ordinary class group modulo squares, the cyclic group $G_0$ of order a power of two fixes a nonzero functional from it to $\mathbb F_2$ by orbit counting. By the Hilbert class field theorem this gives a quadratic extension $J/k$ unramified everywhere with real places split, Galois over $\mathbb Q$. The only possible finite ramification in $J/\mathbb Q$ is at $p$. Its inertia group there has order $h$ by total ramification in $k$ and no further ramification. It has index two, so the fixed field would be a quadratic number field unramified at all finite primes, impossible by the discriminant bound. Thus $k$ has odd ordinary class number.

Put
$$
 B_0=N_{K'/k'}(P+\sqrt Q\,\xi),\quad
 X_0=N_{K/k}\xi,\qquad C_0=N_{K/k}(P^2-Q\xi^2).
$$
They are dyadic units and $B_0,C_0$ are totally positive. If $k'\ne k$, $C_0=N_{k'/k}B_0$. Under failure all valuations of $P+\sqrt Q\,\xi$ are even except possibly at one place above $p$ by [§1 of descent](../descent.md), and the same holds after norm for $B_0$. The exceptional place, if present, lies over the unique prime of $k$ at $p$.

Choose $g_0$ generating $G_0$ and lift it to $\tilde g_0$ on $k'$ fixing that possible exceptional place. This is possible by relative Galois transitivity. Define
$$
 A=\tilde g_0(B_0)/B_0,\qquad
 R=(\tilde g_0(\sqrt Q)/\sqrt Q)\,g_0(X_0)/X_0.
$$
The valuations of $A$ are even. Since $B_0\equiv(\sqrt Q)^{[K:k]}X_0\bmod4$ and $[K:k]$ is odd, $A/R\equiv1\bmod4$ at two. Also $C_0\equiv(-Q)^{[K:k]}X_0^2\bmod4$. Hence when $k'\ne k$, $N_{k'/k}A=g_0(C_0)/C_0$ is totally positive, has even valuations and is a square modulo four at two. The precise square-class and Hilbert reciprocity argument of [§1 of descent](../descent.md) now gives
$$
 \prod_{v:k\hookrightarrow\mathbb R,\ v(R)<0}\operatorname{sgn} v(e)=1
$$
for every unit $e$ of $k$ locally a norm from $k'$ at all finite places. When $k'=k$ the same argument applies with no quadratic step.

## 2. One difference for every nonsplit condition

Take an odd primitive root $g\bmod p$ lifting $g_0$ (or choose $g_0$ as its image). Use the unit $E=\zeta_p^{(1-g)/2}(1-\zeta_p^g)/(1-\zeta_p)$. Let $\sigma$ be the unique involution of $G_0$. Use
$$
 e=N_{K/k}(E)/\sigma N_{K/k}(E)
$$
and all its conjugates in $k$. Above $2,p$ and every prime dividing $D$, the decomposition group in $G_0$ is nontrivial, by the two order assumptions or total ramification. It contains $\sigma$. Thus the local norm to the rational completion of each test unit is one. The projection formula gives the local norm condition exactly as in [§2 of descent](../descent.md). Elsewhere the quadratic extension is split or unramified, and units are norms.

## 3. The surviving sign

The sign bits of $X_0$ and $N_{K/k}E$ are respectively the sums along fibers of the upper-quarter indicator and $E_g$ in [the interval calculation](binary.md). Work in $\mathbb F_2[Z]/(Z^h-1)$, where $Z^h-1=(Z+1)^h$. Let $w=w(2)$ as in that calculation. The order of 2 in $G_0$ is $h/w$ under the hypotheses, so $w\le h/4$. These two sign polynomials have multiplicities $w-1$ and 0. The sign polynomial for $R$ is the first one multiplied by $1+Z^{\pm1}$, possibly plus the constant-vector polynomial, of multiplicity $h-1$. Hence its multiplicity is $w$. For $e$ the second polynomial is multiplied by $1+Z^{h/2}$, giving multiplicity $h/2$. The correlation of the signs of $R$ against all translates of the signs of $e$ is the product with one argument reversed. Its multiplicity is
$$
 w+h/2\le3h/4<h.
$$
So some conjugate has a nonzero bit, contradicting the sign test. The proof requires no separate difference for each prime in $D$.

## 4. Infinitely many levels

For example, take $p\equiv1\bmod16$ where 2 is not a fourth power. Such primes have $w=2$ and $h\ge8$. They have positive density by Chebotarev applied to $\mathbb Q(\zeta_{16},\sqrt[4]2)$: the extension over $\mathbb Q(\zeta_{16})$ is quadratic since $\sqrt2$ belongs to that field while $\sqrt[4]2$ cannot belong to an abelian extension (its real field is not normal). The nonidentity element of the relative group is central, and Frobenius there fixes the roots of unity but fixes no fourth root of 2. At each such $p$ there are infinitely many admissible choices of $D$, for example by using distinct primes that are quadratic nonresidues modulo $p$. This quantifies over levels and coefficient families separately and does not assert that every fixed $D$ works at every one of these primes.

See the [checks](binary.py) and [log](binary.txt). Standard inputs include Hilbert class field theory, quadratic Hilbert symbols, Chebotarev and the cyclotomic decomposition law. The deduction is written mathematics awaiting review.
