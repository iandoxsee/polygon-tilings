# When real signatures fall short, try a finite prime

**Proof draft.** At conductor 29 the [moving-space test](moving.md) needs 12 independent bits. Real signs give only 9. Quadratic residues at the prime 59 supply all 12, settling the ordinary class-group step. The 9 signs then suffice to extract a four-factor relation even for complex roots.

![At conductor 29 the real and finite ranks are 9 and 12.](auxiliary.svg)

## Criterion

Write $n=2^b m$ with $m>1$ odd, $K=\mathbb Q(\zeta_m)^+$ and $G=\operatorname{Gal}(K/\mathbb Q)=A\times T$ with $A$ of odd order and $T$ of 2-power order. Choose $g\in A$ of order $d>1$ in the decomposition group at two. Use its odd-order representative modulo $m$ and the odd lift $s$ modulo $2m$. Put
$$
 E_s(x)=x^{(1-s)/2}\frac{1-x^s}{1-x},
 \qquad e=1-\frac1d\sum_{i=0}^{d-1}g^i.
$$
Choose a prime $\ell\equiv1\pmod m$ and $z\bmod\ell$ of order $m$. For $j\in G$ put
$$
 v_j=[E_s(z^j)\text{ is a nonsquare in }\mathbb F_\ell],\qquad
 y_j=[E_s(\zeta_m^j)<0].
$$
Ask that translates of $(1+g)v$ have rank $|G|(1-1/d)$. Compute
$$
 c_a=\sum_{t\in T} y_{at}\pmod2,\qquad
 B=\{a\in A:c_a\ne c_{ag^{-1}}\}.
$$
Require $B\ne\varnothing$. Under the hypotheses of [the square-class proof, §1](class-growth.md), including $Q\not\equiv2\pmod4$, a failure at $n>12$ forces a square product of exactly $|B|$ distinct factors $D_j$ there. For real roots and even $PQ$ the finite rank test alone forces a two-factor square. Thus for fixed coefficients and any fixed upper bound on $|B|$, all sufficiently large indices passing these tests have a witness by [the short-product estimate](class-growth.md#3-lifting-a-short-square-relation).

For $Q\equiv2\pmod4$ and $b\ge2$, the same eventual assertion follows by sampling with stride two. The second coefficient becomes $Q^2$, and reducing the index from $n$ to $n/2$ leaves $m$ unchanged. See [the sampling argument](class-growth.md#6-repeated-primes-in-the-remaining-complex-family).

## Proof

Finite bits give an equivariant homomorphism from units modulo squares by reduction at the primes $\zeta_m\mapsto z^j$. The $e$ component of units modulo squares has dimension $|G|(1-1/d)$ by Dirichlet's unit theorem and odd-order averaging. Thus finite rank gives the same odd-index conclusion as full real signs in the single-shift determinant calculation in [the moving-space proof](moving.md). Consequently $e\operatorname{Cl}(K)[2^\infty]=0$, and $g$ fixes all primes over divisors of $m$ by the same Euler factors. It fixes primes over two by choice.

Identify sign vectors with $\mathbb F_2[G]$ by $y\mapsto\sum_j y_j j^{-1}$, so translation of arguments by $g$ is multiplication by $g$. Unit signatures form an ideal $Y$. Put
$$
 C=\sum_{a\in A}c_a a^{-1},\qquad C^*=\sum_{a\in A} c_a a.
$$
Then $C\in Y$. Indeed raise the group-ring element of $y$ to a power $2^k$ divisible by the exponent of $T$ and congruent to 1 modulo the exponent of $A$. This collects the coefficients along the fibers over $A$. Also $eC=C$ since the product of the $g$-translates of $E_s$ is 1 by telescoping and $s^d\equiv1\pmod{2m}$. The kernel of the narrow-to-ordinary class map identifies with $\mathbb F_2[G]/Y$ by weak approximation and principal ideals. Thus the $e$ component of the narrow 2-primary group is elementary abelian and killed by $C$.

Let $L=\mathbb Q(\zeta_n)^+$, $H=\operatorname{Gal}(L/K)$ and $V$ the space of quadratic characters of $L$ unramified at all finite places. Lift $A$ by acting trivially on the dyadic factor. By the inertia argument in [the moving-space proof](moving.md), $e(V^H)^\vee$ is a quotient of the $e$ component of the narrow 2-primary class group of $K$. Indeed the central extension splits by inertia at two and its finite inertia groups are fixed pointwise by $g$. Thus $C^*$ kills $V^H$ by duality. It kills $V$ as well. Otherwise its image is a nonzero $H$-stable binary space and so has a nonzero fixed vector by orbit counting. Yet $C^*$ is invertible on its own image since $(C^*)^{2^k}=C^*$ for some $k>0$.

The lift of $g$ belongs to $J$ in the square-class proof. At an exceptional odd place the decomposition group upstairs maps onto the one downstairs and contains the unique odd-order lift since $H$ is a 2-group. At this degree-one place decomposition equals inertia. Applying $C^*$ to $[w_g]=[D_gD_1]\in V$ gives the square on $B$ since the coefficient vector is $C^*(1+g)$. For real roots and even $PQ$, the ratios are totally positive, so we can use characters with split real places and the ordinary class group throughout. Then $eV=0$ and $e[w_g]=[w_g]$ by telescoping.

## Combining finite and real bits

More generally one can retain the notation of [the moving-space test, §1](moving.md). For each chosen finite prime and root define the extra row
$$
 f_{\ell,a}=\sum_{t\in T} [1-z^{at}\text{ is a nonsquare modulo }\ell]\pmod2
$$
with the same representatives used for $f$. Keep condition 1, require $D\in(f)$, and relax condition 2 to $D^{(j)}\in(f,f_{\ell_1},\ldots,f_{\ell_k})$ for every powering permutation in that condition. Here $D^{(j)}$ means replacing $[a]$ by $[a^j]$. This suffices for the same conclusion.

Indeed the finite row of the unit $E_s$ at odd-order multiplier $u_1$ sums over $T$ to $(1+[u_1^{-1}])f_\ell$ since $z$ has odd order and is a square. On each selected character family the rows of the projected generator together generate the whole projected group algebra, first modulo the nilpotent ideal of the 2-group and hence on the full algebra. Multiplication by the tuple of rows is therefore injective on that component. The generator's conjugates consequently have full rank in projected units modulo squares. The determinant proves ordinary vanishing there. To handle the narrow kernel, the image of $D$ under index inversion $[a]\mapsto[a^{-1}]$ belongs to the signature ideal $Y$. In fact on the selected components the factor $1+[u_1^{-1}]$ is invertible, and the real row from $E_s$ lifts from $A$ to $G$ by the powering argument above. Now use duality and the same passage to $V$. In the split-real setting one can omit the extra requirement $D\in(f)$.

## Checks

[Direct computation](audit_auxiliary.py) uses actual finite-field values. Of 499 odd conductors $3\le m\le1000$, the one- and two-shift [sign search](audit_moving.py) succeeds on 466. The twelve additional certificates here all fail that search. At $m=29$, $g=16$, $\ell=59$, $z=4$, we get $B=\{20,23,24,25\}$ using odd-order representatives modulo 29. At $m=231$ the real signatures give 32 of 40 dimensions and the prime 463 supplies all 40. The resulting relation has length ten.

~~~sh
python3 -B audit_auxiliary.py | diff - auxiliary.txt
~~~

[Recorded output](auxiliary.txt). The computations check ranks and support sizes only. The argument is on paper, with no priority or Lean verification claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, checks and writing.
